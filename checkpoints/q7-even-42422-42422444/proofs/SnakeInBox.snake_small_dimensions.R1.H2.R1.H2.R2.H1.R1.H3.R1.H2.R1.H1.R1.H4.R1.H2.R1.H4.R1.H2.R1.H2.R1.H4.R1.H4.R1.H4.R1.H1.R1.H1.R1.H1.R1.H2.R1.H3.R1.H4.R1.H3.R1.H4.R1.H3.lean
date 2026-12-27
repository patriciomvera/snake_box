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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7674737344151785357360) (lf 90117)) (node (lf 6778363941) (lf 8412616101106624823320) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 8412724213885960978504) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040037) (lf 7231979435594699227144) (lf 2040037) (lf 2040037))) (node (node (lf 79791760605869320014209030) (lf 105562176487435) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915460010125) (lf 112155823800360) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1103486371437723656) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 8781397853597086302220) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1026920779927552054) (lf 14026940553) (lf 14026940553)) (node (lf 65424633159703) (lf 9372062976718496792620) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967005383) (lf 1103475378334548006) (lf 14967005383) (lf 14967005383)) (node (lf 17249067233) (lf 909828289731313684) (lf 17249067233) (lf 17249067233))) (node (node (lf 828746454143238280) (lf 136348770959444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019871287591070) (lf 136347495596090) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587355) (lf 6493920521460625080328) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3490145) (lf 7305793463174249873470) (lf 1204359)) (node (lf 56628540137507) (lf 9371927857734559154200) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646789) (lf 9150566957436944203852) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 8191291192222633558024) (lf 7315497005) (lf 7315497005))) (node (node (lf 5167751181) (lf 83568521052171) (lf 5167751181) (lf 5167751181)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 101164466003980) (lf 16040714443) (lf 16040714443)) (node (lf 17114800375) (lf 7453376395475658784780) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 126453166161978) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8412616117599299239990) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8781559987581718446100) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7453160220494521352200) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7674593222366639472676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 1026915279751708712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698520779) (lf 1035951066443415636) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 8781316788803793485836) (lf 17114718383) (lf 17114718383))) (node (node (lf 647215) (lf 109955994943499) (lf 647215) (lf 647215)) (node (lf 35737416572945) (lf 1026915279751823404) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448521) (lf 1103492969312894996) (lf 14027448521) (lf 14027448521)) (node (lf 1040507) (lf 6493947549655459119124) (lf 1040507) (lf 1040507))) (node (node (lf 10201768068) (lf 1144019866924613643) (lf 10201768068) (lf 10201768068)) (node (lf 1116998273120780440) (lf 9150566945342316298294) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990912328639266970) (lf 1103490773510832196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 1116976278524985368) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1144019866924777536) (lf 1613893) (lf 1613893)) (node (lf 13134568224772871192612) (lf 7453223270889304653832) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309887) (lf 7674728330355460833316) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 59926403964941) (lf 125351036928040) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 9150612004428334268512) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753461969072) (lf 7010456379322219577356) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7600842271574581133446) (lf 94567328596012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417811) (lf 9371864818334892130348) (lf 417811) (lf 417811)) (node (lf 14698569923) (lf 134702523695130) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529118) (lf 7305658332095684329492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715326495144419672198) (lf 981896878281670732) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148527) (lf 109956800512058) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160135155916) (lf 5682227753418909384712) (lf 123160135155916) (lf 123160135155916)) (node (lf 3391773) (lf 8191210135125922136086) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 918817891968040984) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 8043699260418551283784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 7674611221371986198536) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 7305793449980110340134) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 999903583229689918) (lf 155659)) (node (lf 94569074278532) (lf 918817892505059352) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477224663142154248) (lf 8486529204579442917448) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 136354878750920) (lf 8191210127429340741640) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 900803497552822404) (lf 123154362793995) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846771849111306380) (lf 1117004865827602472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 1103496267042521096) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 105562176487482) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 100061195747382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 1103486373450989606) (lf 16577716375) (lf 16577716375)) (node (lf 17249018049) (lf 7305766418486741418004) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 1035947767908483130) (lf 4362592305) (lf 4362592305)) (node (lf 17114587295) (lf 7305577260705321746440) (lf 17114587295) (lf 17114587295)) (node (lf 3326251) (lf 828759098794573850) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8191291225207982391364) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 9371954879332323426328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399305) (lf 9371954907919625748556) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291503) (lf 5682263784414951669772) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774698310208405636) (lf 1026904286984699928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 1144039658134208552) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1103496267310956556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2089207) (lf 6124994653782087483412) (lf 2089207) (lf 2089207))) (node (node (lf 172051) (lf 900825487650652224) (lf 172051) (lf 172051)) (node (lf 7010591510958326464662) (lf 8265060179407863906358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1103503966308384816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))) (node (node (lf 778271) (lf 1117019160754192486) (lf 778271) (lf 778271)) (node (lf 5570617411) (lf 9150485886046581620800) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 6125012661583527231496) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 828759099465662500) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 32438613270563) (lf 864791188308672552) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 1144039658134208596) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 6493929530858903093260) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 9328820264) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 864785692092792876) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101206733) (lf 1103472078725873686) (lf 15101206733) (lf 15101206733)) (node (lf 1007709) (lf 7305604288900155785236) (lf 1007709) (lf 1007709))) (node (node (lf 84022336846697872777953286) (lf 109960223162440) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869909) (lf 1103512763743715396) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223))) (node (node (lf 794655) (lf 8412490000317058220056) (lf 794655) (lf 794655)) (node (lf 55531042054213) (lf 9150566950839874437184) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 828753600028393480) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 105558753935400) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 9372063007504822370404) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 6125057699778824273932) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1035922479140995116) (lf 12282388627) (lf 12282388627)) (node (lf 1531274456545771540) (lf 1103496268250480666) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 141304358887615) (lf 8781397857995132813332) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1677910025) (lf 1026932874555457612) (lf 1677910025) (lf 1677910025)) (node (lf 96111964126363120197550110) (lf 1035937872303685690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451407) (lf 6493884492663606050824) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 8781532967083465801750) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 1143997876692008984) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 9371864833728054919240) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 7305703361494888349704) (lf 15503777959) (lf 15503777959)) (node (lf 3342667) (lf 7674737338654227218470) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 936856486981271620) (lf 548883)) (node (lf 1026915284114751620) (lf 1008889885857841176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 9371981927318366765128) (lf 14027399367) (lf 14027399367)) (node (lf 15235375275) (lf 8191237149027105013768) (lf 15235375275) (lf 15235375275))) (node (node (lf 221195) (lf 819738704125280280) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 125351037141032) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 666609718919331852) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 882806691430170636) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 5637619723) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 7379562420672666271798) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040033) (lf 1103496269055787046) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 8191237155624174780436) (lf 3162371) (lf 3162371))) (node (node (lf 119857170497674) (lf 1144034161448697946) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115557171377) (lf 1117015860944044090) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321745) (lf 8781316786604770230280) (lf 6510321745) (lf 6510321745)) (node (lf 3178801) (lf 891813891624452122) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3408231) (lf 8191291228506517274698) (lf 1597603)) (node (lf 1035923583015338118) (lf 819749693805658152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 9371981929517390020684) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538181550126) (lf 6493920523659648335884) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828891447050372) (lf 1116976279800709144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226791) (lf 7084369473998944649260) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 1103472078591655956) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023607) (lf 7305586274501646270484) (lf 2023607) (lf 2023607))) (node (node (lf 5704458261) (lf 105562445086784) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 9371864823832450269238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 134703463465030) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 7674539171474529533974) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 864774695634141208) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 8412634137495366893632) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7453178234893030866952) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 855785095276511268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 1026920777309929512) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 8412724223781565628506) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105583) (lf 7674521151578461880332) (lf 2105583) (lf 2105583))) (node (node (lf 1433739) (lf 125353386082344) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 8043681230626878980140) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 1103489670912180246) (lf 15101206673) (lf 15101206673)) (node (lf 2105565) (lf 6493992585651732906004) (lf 2105565) (lf 2105565))) (node (node (lf 87421443301523) (lf 1035937874518523976) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104749883086422042) (lf 918839882200645690) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321741) (lf 1103512763877933126) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079))) (node (node (lf 794641) (lf 7379517368183718068248) (lf 794641) (lf 794641)) (node (lf 125907840311491) (lf 9150593972437638709312) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 7453232278088559411208) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 7674638259462424887334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 1116998268757737512) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 666607519896076296) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 7305649320498383061004) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 864791193341919286) (lf 5435957257) (lf 5435957257)) (node (lf 169328146415636) (lf 8412697176895033917484) (lf 169328146415636) (lf 169328146415636)) (node (lf 1728711) (lf 134702523777060) (lf 1728711) (lf 1728711)) (node (lf 140203773386943) (lf 7231916391796985692180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893333) (lf 123151745449991) (lf 10268893333) (lf 10268893333)) (node (lf 140200686117047) (lf 1008918473160097850) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357382577569822) (lf 7453115184498247565320) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 8191291199919214952470) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 8412580072309605793816) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 1035937872303784008) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941351) (lf 8781442887394336833544) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 855785096081817648) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 999907981276201030) (lf 1138821)) (node (lf 30239724216359) (lf 1143997876692221976) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 1035940071327039564) (lf 13490512009) (lf 13490512009)) (node (lf 15168258218) (lf 8191246156226359771144) (lf 15168258218) (lf 15168258218))) (node (node (lf 1269899) (lf 900803493189844999) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1008926169741606952) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 738667312957390860) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 7231979437793722482700) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 123154362794042) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 2039961) (lf 134702523826218) (lf 2039961) (lf 2039961)) (node (lf 3252619) (lf 8191246162823429537812) (lf 3252619) (lf 3252619))) (node (node (lf 172045) (lf 1026943869671735392) (lf 172045) (lf 172045)) (node (lf 1153027620231151800) (lf 1117019159478976570) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 6493929528659879837704) (lf 17248821471) (lf 17248821471)) (node (lf 3309873) (lf 7674737332057157451802) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 918828887084204072) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500754599946) (lf 1035947767908483156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958063) (lf 7305577262904345001996) (lf 1958063) (lf 1958063))) (node (node (lf 253963) (lf 9060171816) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 101165002874900) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924214) (lf 8781325800401094754324) (lf 25233924214) (lf 25233924214))) (node (node (lf 83572884127876) (lf 1035933476472012864) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 1035927976699134006) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 1103489673596534846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 981868287690604568) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1008911876090396736) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 828752500516749320) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522875) (lf 936849888569327652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 112155286781992) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9371972930014716657754) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040730801) (lf 6125012663782550487052) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695879) (lf 136348502523944) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 9150485875051465343020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 1103503964563554326) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 8191093040436098662420) (lf 1810621) (lf 1810621))) (node (node (lf 12282175639) (lf 1117002668079775816) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 1026926274868150330) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 1103503968455868496) (lf 761933) (lf 761933)) (node (lf 3244315) (lf 891813891356016662) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 9150404799263056248856) (lf 1335331) (lf 1335331)) (node (lf 1026932878649893058) (lf 9150620994035402981440) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13208400238163494748198) (lf 6494019600652427411464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 9060024331) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059277) (lf 1008916274136809512) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769868) (lf 1103473177297993736) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023669) (lf 7231871351402665394188) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 100064886947894) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 9150593961442522431532) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826967) (lf 1103492970386636836) (lf 1826967) (lf 1826967)) (node (lf 1153061708313116862) (lf 8781442893991406600212) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 101715094446217) (lf 125353654517844) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833759) (lf 119852807913530) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321375) (lf 5534689829625983565832) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 828752501724708890) (lf 3309863) (lf 3309863))) (node (node (lf 3020234789) (lf 7527172385566955733016) (lf 3020234789) (lf 3020234789)) (node (lf 15503843527) (lf 8412697192288196706376) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 909828288926007304) (lf 1892581) (lf 1892581)) (node (lf 3293521) (lf 999900284157935664) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 882809992917844030) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8486403077401597247512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 8486511190180933402696) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876169) (lf 7305766411889671651336) (lf 1876169) (lf 1876169))) (node (node (lf 684626317392527492) (lf 112159246352395) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846773498580123812) (lf 981896874993221672) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 1103489669972656136) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 14027202705) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 864791188308705334) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14161600663) (lf 1103478676869480486) (lf 14161600663) (lf 14161600663)) (node (lf 17249067201) (lf 936849887495585812) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269787) (lf 139646433132555) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 139646433132602) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967070879) (lf 828743704423596040) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 6494019610548032061466) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7674728344649111994430) (lf 1335431)) (node (lf 56628540203047) (lf 8412724187497681911832) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 9371927886321861476428) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194458083372) (lf 8781587002582412951560) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 81000834017446539126980612) (lf 981868287690473483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1117015860944044072) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1103489670241091596) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 8781559983183671934988) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 136347495383051) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 9150485880549023481910) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103490772168654896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 8191291198819703324692) (lf 3449251) (lf 3449251))) (node (node (lf 253979) (lf 1117018061242564708) (lf 253979) (lf 253979)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7674521149379438624776) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 6494019616045590200356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1333088032240467976) (lf 1116987273641295912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698537163) (lf 1117015860944044116) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 5682272791614206427148) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044590002182) (lf 5637472263) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1116987273641410604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206735) (lf 1103496267847827476) (lf 15101206735) (lf 15101206735)) (node (lf 1007707) (lf 828747003763834900) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 1144019867797536832) (lf 1237015) (lf 1237015)) (node (lf 136351858475160) (lf 8412724203990356328502) (lf 136351858475160) (lf 136351858475160)) (node (lf 999919527894007962) (lf 1103492972534120516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 7231871356900223533078) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 1143997876691861528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530505150531) (lf 8265123235300205346880) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603340847750348836) (lf 7674584199774221926408) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3350935) (lf 7453376408669798318116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 136347495383080) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 9150621011627589025888) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007735) (lf 7231817308207136849932) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 94563637493767) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 981879282807242796) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103489671180615706) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 7453232284685629177876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 1008918473160097803) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 981894675969933370) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7305793441184017317910) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 83568521330712) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 8265060189303468556360) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911015) (lf 828759097586614280) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 7453367402570055188518) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 1071961177267748926) (lf 286731)) (node (lf 125355869642914) (lf 8412634115505134338072) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 9150611991234194735176) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040878283) (lf 8781505937789120135176) (lf 16040878283) (lf 16040878283))) (node (node (lf 900803498022609030) (lf 126452897726475) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 846773498580074636) (lf 1144026463994478632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7231916387398939181068) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 105557411708939) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 1008906378532044854) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577519767) (lf 1103489671985922086) (lf 16577519767) (lf 16577519767)) (node (lf 2105569) (lf 7305793440084505690132) (lf 2105569) (lf 2105569))) (node (node (lf 120407194820755) (lf 1035947770123173978) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028272) (lf 1117012562409111610) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 7453151213295266594824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 7231916395095520575514) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3457381) (lf 7674755370644922777670) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 9150611964845915668504) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399305) (lf 9150611993433217990732) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740300070958) (lf 6051198665889813790732) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 918813498284261508) (lf 1026904284635267083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 1117019159478976552) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103503963892465676) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 6493929535256949604372) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704425491) (lf 105558753935367) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 8412634131997808754742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584816600607743361050) (lf 1103512762401538096) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 7231817313704694988822) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 1144050654123114616) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 9371846814931498893376) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 828747002958528520) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7010555471708161441828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 900819985864507432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1117019159478976596) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718383) (lf 7231799293808627335180) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 119855827861544) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 8412580083304722071596) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 1103473178237517846) (lf 14027432081) (lf 14027432081)) (node (lf 893021) (lf 7674539170375017906196) (lf 893021) (lf 893021))) (node (node (lf 10256524826167014998022) (lf 981894678989979720) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 9371981917422762115126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869901) (lf 1103492972668338246) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 7231889371298733047830) (lf 3162391) (lf 3162391))) (node (node (lf 204817) (lf 9150359763266782461976) (lf 204817) (lf 204817)) (node (lf 55531042086981) (lf 9371927879724791709760) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 7010510420318724866056) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 828759099599880230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 981890277923356712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849485) (lf 9372063008604333998182) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007715) (lf 6272631652368769122316) (lf 1007715) (lf 1007715))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 100067571941522) (lf 1116987273641623596) (lf 100067571941522) (lf 100067571941522)) (node (lf 12544200348022960848916) (lf 1103473179177041956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141304358756543) (lf 7231889370199221420052) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1677893641) (lf 1117004867103031372) (lf 1677893641) (lf 1677893641)) (node (lf 96114251527134608588390430) (lf 1117002666804314170) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451359) (lf 828739306377019400) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 7674737329858134196246) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 7379562404179991855128) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 981894675970031688) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526599) (lf 7453277314084833198088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 8191246172719034187814) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 999906881764573252) (lf 548899)) (node (lf 125355869642884) (lf 1026904284635758616) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399367) (lf 9372062992111659581512) (lf 14027399367) (lf 14027399367)) (node (lf 15973761226) (lf 8781532959386884407304) (lf 15973761226) (lf 15973761226))) (node (node (lf 352267) (lf 819738704393715736) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 126450682986536) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1103464381473275916) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 891813890684928012) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 9328820282) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 864791189650931766) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843353) (lf 1103503965637296166) (lf 1843353) (lf 1843353)) (node (lf 3187075) (lf 8781532965983954173972) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 1026943867054456839) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695665) (lf 1144037459110920250) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348688) (lf 5682272789415183171592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 7305793443383040573466) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 94561892663336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9372062994310682837068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958119) (lf 828743704692031500) (lf 1958119) (lf 1958119))) (node (node (lf 253969) (lf 1143997877296545816) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 7527091331768779194412) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1103473178103300116) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 7453160227091591118868) (lf 2039929) (lf 2039929))) (node (node (lf 5704425477) (lf 981890277923356683) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 981884780365381686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 134704134553680) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 6272631657866327261206) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 900803493189976088) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150503900445091135552) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 7674539163777948139528) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 882806693040783396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 1144014369366392872) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162629) (lf 8486511200076538052698) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958097) (lf 8191029985643268849676) (lf 1958097) (lf 1958097))) (node (node (lf 1695883) (lf 125353654517800) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 8265042159511796252716) (lf 12953460909) (lf 12953460909)) (node (lf 8265082710607389065360) (lf 1103490770423824406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 828752501322055700) (lf 2105533) (lf 2105533))) (node (node (lf 10268893331) (lf 1117002666804314119) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 105558753935418) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 1103496271471706186) (lf 794717) (lf 794717)) (node (lf 3293463) (lf 8191147084731138834454) (lf 3293463) (lf 3293463))) (node (node (lf 794689) (lf 819738700702728216) (lf 794689) (lf 794689)) (node (lf 125907840344261) (lf 9371954901322555981888) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7674593206973476683784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 1144019866924613672) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1103464381204840456) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 7674584201973245181964) (lf 811059) (lf 811059))) (node (node (lf 401425) (lf 900819990092513334) (lf 401425) (lf 401425)) (node (lf 20669825044) (lf 9150566939844758159404) (lf 20669825044) (lf 20669825044)) (node (lf 1728663) (lf 1103486373316771876) (lf 1728663) (lf 1728663)) (node (lf 1153061708850118878) (lf 7305703368091958116372) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 101715094462601) (lf 123151745449995) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117039) (lf 1026932871938015290) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321435) (lf 7674476113383164837896) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 6125057707475405668378) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 8486367048604578218008) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1117002666804412488) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 855785093397463048) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 882806693846089776) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1071965575314260038) (lf 1204357)) (node (lf 56628003282983) (lf 8265123213309972791320) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 1117004865827668044) (lf 14027399365) (lf 14027399365)) (node (lf 130857051963562) (lf 8781541966586139164680) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1400971) (lf 900803497418096664) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1103473177566429196) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 7305766414088694906892) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 123154631229498) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101141145) (lf 1103512761998884906) (lf 15101141145) (lf 15101141145)) (node (lf 3260675) (lf 8781541973183208931348) (lf 3260675) (lf 3260675))) (node (node (lf 761877) (lf 1035951068658057312) (lf 761877) (lf 761877)) (node (lf 1153027620231151792) (lf 1144050653250650170) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305041) (lf 828744803935240200) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 6272640672762163413028) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 94563637493800) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1117012562409111636) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 7453151215494289850380) (lf 17114718439) (lf 17114718439))) (node (node (lf 385035) (lf 9328607272) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 9371765739143089799212) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502292496) (lf 1103486372243030036) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3080313) (lf 6051225691885624573972) (lf 3080313) (lf 3080313))) (node (node (lf 10201768082) (lf 1116998268757737479) (lf 10201768082) (lf 10201768082)) (node (lf 136902151184537) (lf 1116992771199762486) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253867210) (lf 1103490773108179006) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293453) (lf 7674584207470803320854) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1008889885857480728) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1026926274868314176) (lf 14161633475) (lf 14161633475)) (node (lf 1603340847750594628) (lf 7010501413119470108680) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162431) (lf 1071957877390688292) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 5637619752) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 9150621008329054142554) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2105553) (lf 6272586616372495335436) (lf 2105553) (lf 2105553))) (node (node (lf 1433759) (lf 136348770959400) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 918828887621337132) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1103512760656707606) (lf 1794259) (lf 1794259)) (node (lf 140753864720572) (lf 6494001592850987663380) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 100615985488019) (lf 1144024265575612488) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956091) (lf 1116998268757737530) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 1103512764549021776) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 936849887629803542) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 9371765728147973521432) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 9371981922920320254016) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208400242012120989734) (lf 828755799051681800) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 100064886702087) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 1026930672914726952) (lf 103915728511141) (lf 103915728511141)) (node (lf 990904631520952460) (lf 1103475376321282056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 7305658327697637818380) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 981884783653765174) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 9150611975841031946284) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 1103496268921569316) (lf 2023623) (lf 2023623)) (node (lf 1148553160883421374) (lf 855785094202769428) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10268876937) (lf 126452897726548) (lf 10268876937) (lf 10268876937)) (node (lf 864796144030826654) (lf 123151745450042) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862863) (lf 5682263782215928414216) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326247) (lf 7010501423015074758682) (lf 3326247) (lf 3326247))) (node (node (lf 55528357437477) (lf 900803493995544600) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 8486484168583169130568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999717) (lf 936849886690279432) (lf 16711999717) (lf 16711999717)) (node (lf 3342673) (lf 1071957878195994672) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 891817192172601406) (lf 286725)) (node (lf 125905692565667) (lf 9150485864056349065240) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 9150593976835685220424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983305) (lf 7453340364479616499720) (lf 16711983305) (lf 16711983305))) (node (node (lf 7379382255801213173892) (lf 9060384779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 792728653582860428) (lf 1008918473160097832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 1103490769484300296) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 936845489248239752) (lf 1116992772475125814) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503578662) (lf 900819985864540214) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 134702523793446) (lf 16577716423) (lf 16577716423)) (node (lf 2105593) (lf 999900282278887444) (lf 2105593) (lf 2105593))) (node (node (lf 3959644179) (lf 139647305891924) (lf 3959644179) (lf 3959644179)) (node (lf 1144019320927797406) (lf 1008926169741606970) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 7010429355525432049672) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 828755800259641370) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3375461) (lf 7674737351848366751806) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 8486511163792654336024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 8412724216084984234060) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8781650052977196253192) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 1008889888475185176) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 1144037459110920232) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1103490769752735756) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 5682272796012252938260) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 136348770959418) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9371846809433940754486) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961290) (lf 1103492971191943216) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 8781587009179482718228) (lf 3547567) (lf 3547567))) (node (node (lf 253975) (lf 1117019159478976519) (lf 253975) (lf 253975)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 8191029983444245594120) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 828755800930730020) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 1333091880732491784) (lf 1144008871808172072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698504387) (lf 1144037459110920276) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 6051207673089068548108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 9060384808) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 1144008871808286764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432137) (lf 936830094608564244) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 7010456383720266088468) (lf 1007675) (lf 1007675))) (node (node (lf 30238247673875) (lf 918844284206678088) (lf 30238247673875) (lf 30238247673875)) (node (lf 1116998273120780440) (lf 9150593966940080570422) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 1103496271069052996) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 253977) (lf 7379472332187444281368) (lf 253977) (lf 253977)) (node (lf 46734412161093) (lf 8412697187890150195264) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 8191093033839028895752) (lf 15369789637) (lf 15369789637)) (node (lf 3375425) (lf 7674737337554715590692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 59926672416781) (lf 139646432919592) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 9372063005305799114848) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 7305604284502109274124) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 94563637493771) (lf 1140957193) (lf 1140957193)) (node (lf 3691405331) (lf 1008900880974118956) (lf 3691405331) (lf 3691405331)) (node (lf 46734814781461) (lf 1103490770692259866) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902398014) (lf 7674593213570546450452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910037) (lf 1008918476045942860) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 1008916274136809530) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 6124949611188743929864) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 7674728322658879438870) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 1026904284635545624) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8486421118188385828936) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7010555456314998652936) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 7674728331454972461094) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 891820490707484740) (lf 548875)) (node (lf 1026915284114751620) (lf 9150503878454858579992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 9371972920119112007752) (lf 13490512069) (lf 13490512069)) (node (lf 16040878251) (lf 7453367386077380771848) (lf 16040878251) (lf 16040878251))) (node (node (lf 1138699) (lf 83571943735320) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 119852807913512) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1103512759717183496) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 7305703363693911605260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812127763) (lf 109960223064122) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 1026920777309962294) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568218308758) (lf 1103490771497566246) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105537) (lf 7453367392674450538516) (lf 2105537) (lf 2105537))) (node (node (lf 86871821664394) (lf 1117012562409111563) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421881) (lf 1026943867054456890) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7305703371390492999706) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3506533) (lf 8191264204709729747014) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9150620972045170425880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646729) (lf 9371972922318135263308) (lf 1646729) (lf 1646729)) (node (lf 1648378493358686254) (lf 6124985642184786214924) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7527046280383705464964) (lf 1035911486239457304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1144050653250650152) (lf 12819226795) (lf 12819226795)) (node (lf 44535523156041) (lf 1103512759985618956) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023655) (lf 828744804740546580) (lf 2023655) (lf 2023655))) (node (node (lf 204821) (lf 105562176651328) (lf 204821) (lf 204821)) (node (lf 9076653869361651925142) (lf 8486421108292781178934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 134702926594110) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 7305604289999667413014) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 774702701744554008) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 918839882737614912) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 7231817306008113594376) (lf 1892579) (lf 1892579)) (node (lf 3522871) (lf 7305703376888051138596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 918834384642424872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 1144040757645852756) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 7305586270103599759372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 123154362794024) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 9150449846254446313516) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 1103478675795738646) (lf 15101206729) (lf 15101206729)) (node (lf 208915397443676) (lf 8191048004439824875540) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10256632915856673923078) (lf 1008916276754251848) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104751532957909018) (lf 9372062982216054931510) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761947) (lf 1103496271203270726) (lf 761947) (lf 761947)) (node (lf 3211543) (lf 828759098526138390) (lf 3211543) (lf 3211543))) (node (node (lf 532505) (lf 819738698957897752) (lf 532505) (lf 532505)) (node (lf 97926681079912863791333380) (lf 8412724209487914467392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 7231871349203642138632) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 7231916401692590342182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 1008911876090232872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301381) (lf 1103458883646619656) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007699) (lf 6493992581253686394892) (lf 1007699) (lf 1007699))) (node (node (lf 139273) (lf 100059450884107) (lf 139273) (lf 139273)) (node (lf 20669939748) (lf 1144008871808499756) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456545656852) (lf 1103475378200330276) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 140204310388959) (lf 7305676346494193844244) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84122774184073) (lf 119852807913483) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372719) (lf 1144024264971190330) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 7231754255613330292744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 864774696976515096) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1008916274136907848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 7674638242969750470664) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 8781559997477323096102) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 1071964475802632260) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035911484024717336) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 1008918473160163404) (lf 1646791) (lf 1646791)) (node (lf 15973761194) (lf 7453376393276635529224) (lf 15973761194) (lf 15973761194))) (node (node (lf 614411) (lf 83566776221707) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 136347495596072) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1103466580496564236) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 909828289194442764) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 119852807700491) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8043645207327418089526) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 1103512761730449446) (lf 2040009) (lf 2040009)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139))) (node (node (lf 221205) (lf 1026943869403299936) (lf 221205) (lf 221205)) (node (lf 869299194305118384) (lf 1117018059967332410) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321437) (lf 6051207670890045292552) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 7674728324857902694426) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 864785690750451752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 1008926169741606996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089199) (lf 7010429357724455305228) (lf 2089199) (lf 2089199))) (node (node (lf 385041) (lf 100064618266664) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 819749695819005996) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 1103478675661520916) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 7674521155976508391444) (lf 25233924214) (lf 25233924214))) (node (node (lf 696341) (lf 981890281211904064) (lf 696341) (lf 696341)) (node (lf 106115288719513) (lf 1008906378532257846) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 134705074077790) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 828752501456273430) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 918817891967893528) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9371864829330008408128) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 8191047997842755108872) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 891813892295540772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 11745452195) (lf 105557411708968) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 8781325796003048243212) (lf 1958065) (lf 1958065))) (node (node (lf 1302663) (lf 126452897726504) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 8412616112101741101100) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1103492969447112726) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7305649324896429572116) (lf 2007261) (lf 2007261))) (node (node (lf 100615985504407) (lf 1117002667811340360) (lf 100615985504407) (lf 100615985504407)) (node (lf 12886450348) (lf 981890277923356730) (lf 12886450348) (lf 12886450348)) (node (lf 6241820749) (lf 1103503968053215306) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 855785094336987158) (lf 3326231) (lf 3326231))) (node (node (lf 6510092313) (lf 8043600154838469885976) (lf 6510092313) (lf 6510092313)) (node (lf 112713432342661) (lf 9150611986836148224064) (lf 112713432342661) (lf 112713432342661)) (node (lf 65427854647335) (lf 8191102041038283653128) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134925950981) (lf 3539327) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915460059301) (lf 918844280247222312) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769924) (lf 1103466580228128776) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 679987) (lf 6494001588452941152268) (lf 679987) (lf 679987))) (node (node (lf 663569) (lf 918834388870463542) (lf 663569) (lf 663569)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1103489671851704356) (lf 1827015) (lf 1827015)) (node (lf 1153061708850118846) (lf 7453277320681902964756) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10268893321) (lf 123154631229524) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117023) (lf 1117004865827602490) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 8190984947447971807240) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 6272631660065350516762) (lf 3227943) (lf 3227943))) (node (node (lf 2751766563) (lf 9150449835259330035736) (lf 2751766563) (lf 2751766563)) (node (lf 13893181639) (lf 1144024264971288648) (lf 13893181639) (lf 13893181639)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 891813893100847152) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 999913478834339920) (lf 1335429)) (node (lf 56628540153895) (lf 8412697165899917639704) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1144026463994544204) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 7674755336560062316552) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 900803493189845003) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1117012562409111592) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1103478675124649996) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 7305793435686459179020) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 125353654517818) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 900819986669961270) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950489) (lf 134702523875376) (lf 16711950489) (lf 16711950489)) (node (lf 3293443) (lf 7674755343157132083220) (lf 3293443) (lf 3293443))) (node (node (lf 761869) (lf 1117015861950873696) (lf 761869) (lf 761869)) (node (lf 1153027620231119024) (lf 7527172407557188288576) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 7231799291609604079624) (lf 17248821457) (lf 17248821457)) (node (lf 3391797) (lf 828753601907441700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 981879282806915112) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 1144034160575987796) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7674512144379207122956) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 105562176487464) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 900814488306401324) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502259728) (lf 1103489670777962516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 6125012668180596998164) (lf 2040055) (lf 2040055))) (node (node (lf 83572884127876) (lf 1116998269764829248) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565532897432) (lf 1144014369366638646) (lf 105565532897432) (lf 105565532897432)) (node (lf 999920078253867162) (lf 1103496270666399806) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326221) (lf 8191093041535610290198) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 1026904284635398168) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1035933474257272896) (lf 15235375299) (lf 15235375299)) (node (lf 1603340847750594596) (lf 7231862342004387381256) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3244351) (lf 7305766427282834440228) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 119852807700520) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 9371981937213971415130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105521) (lf 6493947545257412608012) (lf 2105521) (lf 2105521))) (node (node (lf 1695903) (lf 139646432772107) (lf 1695903) (lf 1695903)) (node (lf 450611) (lf 8412634126500250615852) (lf 450611) (lf 450611)) (node (lf 1728707) (lf 1103473178505953306) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 828753600833699860) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 112159246417996) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 1144019866924613690) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1103512765488545886) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 7305766419586253045782) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 864774695634288664) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 9372062987713613070400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007367) (lf 7231889363602151653384) (lf 15504007367) (lf 15504007367)) (node (lf 3457353) (lf 999900283486847014) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266635) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1035937872303685672) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 1103478674856214536) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 7453232280287582666764) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 1008906378532012043) (lf 14026940557) (lf 14026940557)) (node (lf 65425170161703) (lf 9371972904725949218860) (lf 65425170161703) (lf 65425170161703)) (node (lf 1630359) (lf 1103503965503078436) (lf 1630359) (lf 1630359)) (node (lf 17249067257) (lf 882806691967041556) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393365) (lf 126450682986507) (lf 12416393365) (lf 12416393365)) (node (lf 1144019871287656622) (lf 125351037141050) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862815) (lf 6051198663690790535176) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408169) (lf 7305649328194964455450) (lf 3408169) (lf 3408169))) (node (node (lf 2751766533) (lf 8043681219631762702360) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 9150566955237920948296) (lf 1646665) (lf 1646665)) (node (lf 2040039) (lf 999900281473581064) (lf 2040039) (lf 2040039)) (node (lf 3375445) (lf 7305793455477668479024) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 936853188446388286) (lf 548869)) (node (lf 125905692565637) (lf 9371846792941266337816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477224663142154308) (lf 9371954905720602493000) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2040009) (lf 7674701293364533772296) (lf 2040009) (lf 2040009))) (node (node (lf 900799099506311300) (lf 119855827861515) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123788) (lf 1026932871938015272) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7674611223571009454092) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1144014370239397942) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 918834384642457654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 101166210834470) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 1071957876316946452) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 1008926169741606923) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 1026940568519524410) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 7231790284410349322248) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 7305676349792728727578) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3391845) (lf 8191246189211708604484) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 9150593950447406153752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712329) (lf 9150593979034708475980) (lf 1712329) (lf 1712329)) (node (lf 69826438291535) (lf 5534689831825006821388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552868493) (lf 1008889885857349643) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 1117018059967332392) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1103492968776024076) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 6051207677487115059220) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 139646432919563) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 918834385179476022) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357961242) (lf 1103496269726875696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 6051225692985136201750) (lf 3383707) (lf 3383707))) (node (node (lf 516127) (lf 1117019160485757030) (lf 516127) (lf 516127)) (node (lf 5033746499) (lf 8486403099391829803072) (lf 5033746499) (lf 5033746499)) (node (lf 1876195) (lf 8781325793804024987656) (lf 1876195) (lf 1876195)) (node (lf 3359031) (lf 7010528450110397169700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 100059450884136) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1117018059967332436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 6124994649384040972300) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 5637472267) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 7379562415175108132908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724066449) (lf 1103512760522489876) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007725) (lf 7231817312605183361044) (lf 1007725) (lf 1007725))) (node (node (lf 30238650343447) (lf 918844284475113544) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261784) (lf 9371972910223507357750) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 1103503967650562116) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 7674593214670058078230) (lf 3293455) (lf 3293455))) (node (node (lf 532511) (lf 774702704428941336) (lf 532511) (lf 532511)) (node (lf 55530505183301) (lf 8486484164185122619456) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 6494001586253917896712) (lf 15369789605) (lf 15369789605)) (node (lf 3408193) (lf 8191246171619522560036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 918839882200645672) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 9150621013826612281444) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 7674539165976971395084) (lf 974931) (lf 974931))) (node (node (lf 139277) (lf 94567328809004) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 1026915279752036396) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456545771588) (lf 1103492969715548186) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 14093884496544365527102) (lf 8191102047635353419796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 13745439023113) (lf 1026932874287022156) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 1026930672914726970) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 6272523563778688778248) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522845) (lf 8191237156723686408214) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 1116976278525132824) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 9150503904843137646664) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 8781532975879558823974) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 909834889216999492) (lf 286739)) (node (lf 125355399856260) (lf 981868287690965016) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 9150620998433449492552) (lf 13490512069) (lf 13490512069)) (node (lf 16040681643) (lf 7674728314962298044424) (lf 16040681643) (lf 16040681643))) (node (node (lf 106507) (lf 83565568262155) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 123151745450024) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1103463281961631756) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 855785093665898508) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 112159514787898) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 1116992771199549494) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843401) (lf 1103492970520854566) (lf 1843401) (lf 1843401)) (node (lf 17248821441) (lf 7674728321559367811092) (lf 17248821441) (lf 17248821441))) (node (node (lf 119857371897994) (lf 1117012563684425818) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691389105) (lf 1035951066443415610) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 8191020976244990836744) (lf 6510338129) (lf 6510338129)) (node (lf 3522861) (lf 855785094605422618) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3539301) (lf 8191291226307494019142) (lf 1597587)) (node (lf 819750800901554310) (lf 9372062965723380514840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 9150621000632472748108) (lf 1663051) (lf 1663051)) (node (lf 1648386740299874350) (lf 6272559594774731063308) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 918828891648401546) (lf 1116976279532273688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452267) (lf 819749694074175532) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 1103464382010146836) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 7231799298206673846292) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 105558753935371) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 9150503894947532996662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 134703329247300) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 7453178242589612261398) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 83566776352792) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 7674638258362913259556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 100061195714600) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 1144050653250650196) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 7453160222693544607756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302667) (lf 123151745089547) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 900814489111822380) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 134702523662358) (lf 14027399313) (lf 14027399313)) (node (lf 2105589) (lf 6125057704176870785044) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856606773254) (lf 1026930675263766600) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957843482) (lf 900825483422728250) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321749) (lf 1103503967784779846) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 7231916392896497319958) (lf 3227927) (lf 3227927))) (node (node (lf 794649) (lf 7084369463003828371480) (lf 794649) (lf 794649)) (node (lf 125907571876035) (lf 8486511185782886891584) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 7305703377987562766374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1103463281693196296) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007667) (lf 828752500785184780) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 100064886734902) (lf 3288473609) (lf 3288473609)) (node (lf 20669939732) (lf 8265123224305089069100) (lf 20669939732) (lf 20669939732)) (node (lf 1827027) (lf 1103478676735262756) (lf 1827027) (lf 1827027)) (node (lf 140204310388927) (lf 828759098391920660) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715094462613) (lf 119856096297044) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691372703) (lf 112155823800378) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932668928030) (lf 7305541231908302716936) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195173) (lf 7674755344256643710998) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 8043645190834743672856) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 1026930672914825288) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941383) (lf 8191147077034557440008) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440973) (lf 828759099868315690) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 936857586492899398) (lf 1106053)) (node (lf 30239321546787) (lf 1116976278525345816) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512009) (lf 1026932871938080844) (lf 13490512009) (lf 13490512009)) (node (lf 15973564586) (lf 7674737322161552801800) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155211) (lf 864774695634010119) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 139646433132584) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1103472078054785036) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 936849886958714892) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 119856096297018) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 8265006136212335362102) (lf 135802505339063) (lf 135802505339063)) (node (lf 1646745) (lf 1103478677137915946) (lf 1646745) (lf 1646745)) (node (lf 3227907) (lf 7674737328758622568468) (lf 3227907) (lf 3227907))) (node (node (lf 221197) (lf 1026943867054456843) (lf 221197) (lf 221197)) (node (lf 9445602264933595545776) (lf 1144039658134208570) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321425) (lf 6124994647185017716744) (lf 15101321425) (lf 15101321425)) (node (lf 3260721) (lf 7453376403172240179226) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 900814488306286632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500821782538) (lf 1026940568519524436) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1958095) (lf 7231790286609372577804) (lf 1958095) (lf 1958095))) (node (node (lf 647185) (lf 100059182333963) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 8412535047308448284716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 134702523645972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 8191029990041315360788) (lf 25233924214) (lf 25233924214))) (node (node (lf 83572884127876) (lf 1026926277217255488) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184567) (lf 1026920777310175286) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7231862349700968775702) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 83568521183256) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 981890277923520576) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 909828290805055524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 109955995090984) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551661581) (lf 9150612001129799385178) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936145) (lf 6051225687487578062860) (lf 17248936145) (lf 17248936145))) (node (node (lf 1433735) (lf 126453166161960) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 8486403088396713525292) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 1103496267982045206) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 7674584206371291693076) (lf 2007229) (lf 2007229))) (node (node (lf 10671562903) (lf 1117002666804314123) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 1008911876090232890) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 1103512764146368586) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 882806692101259286) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207314849808) (lf 8264961083723387158552) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907840311429) (lf 9371972915721065496640) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 8781397851398063046664) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 83571943604235) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119232770189) (lf 109956800512040) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 1103472077786349576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13651140118577370775602) (lf 828753600296828940) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5436219409) (lf 100061195714571) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 8412724198492798189612) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 1103490771363348516) (lf 2023647) (lf 2023647)) (node (lf 1153061708849987774) (lf 7674638249566820237332) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12416393367) (lf 125353386082388) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833775) (lf 1144026463994478650) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 8781280757807751200776) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 6493992588950267789338) (lf 3260711) (lf 3260711))) (node (node (lf 6778298403) (lf 9371810764144247308312) (lf 6778298403) (lf 6778298403)) (node (lf 15503794375) (lf 8265123239698251857992) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 936849889374634032) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1071971072872398928) (lf 1597573)) (node (lf 56628003266595) (lf 9150566928849641881624) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912455598217) (lf 8265123241897275113548) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 8781559980984648679432) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 83571944095768) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1144034160575987752) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 134702523580428) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 7674728317161321299980) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 126450682773515) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8043681236124437119030) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475868312) (lf 1103486374122078256) (lf 136354475868312) (lf 136354475868312)) (node (lf 3318163) (lf 8191264177221939052564) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873453092876) (lf 1117015860944044043) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1153027620096901296) (lf 900825484228100160) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942032) (lf 7305586267904576503816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1008900880973791272) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 1026943867054456916) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 8191020978444014092300) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 109960223064104) (lf 647199) (lf 647199)) (node (lf 26941055115281) (lf 94563637608492) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448525) (lf 1103490770289606676) (lf 14027448525) (lf 14027448525)) (node (lf 2039993) (lf 6272586620770541846548) (lf 2039993) (lf 2039993))) (node (node (lf 10000416900) (lf 1116998270033264704) (lf 10000416900) (lf 10000416900)) (node (lf 136352328261814) (lf 8265123229802647207990) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 1103512763341062206) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162383) (lf 6494001593950499291158) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1035911484024356888) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 1116998268757901376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 7305649318299359805448) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 7305793448880598712356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 123151745237032) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 9372063002007264231514) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1712305) (lf 828747003226963980) (lf 1712305) (lf 1712305))) (node (node (lf 1695919) (lf 819749699509993516) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 9150503889449974857772) (lf 483379) (lf 483379)) (node (lf 1728659) (lf 1103478676064174106) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 7231871355800711905300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282224791) (lf 112159514853452) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 918844280247222330) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 7674701301061115166742) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 900803493190123544) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 918844280784126024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007335) (lf 7453250292487068925960) (lf 15504007335) (lf 15504007335)) (node (lf 3490121) (lf 1071957877524906022) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760605864921497911300) (lf 9328607239) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1117002666804314152) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 134702523547656) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7674593209172499939340) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1008906381418037302) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161687) (lf 9150620983040286703660) (lf 65425170161687) (lf 65425170161687)) (node (lf 2023575) (lf 1103512761596231716) (lf 2023575) (lf 2023575)) (node (lf 2105599) (lf 891813891221798932) (lf 2105599) (lf 2105599))) (node (node (lf 12416393353) (lf 136347495596043) (lf 12416393353) (lf 12416393353)) (node (lf 1144019871287656606) (lf 126450682986554) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14967070927) (lf 6124985639985762959368) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))) (node (node (lf 6778331173) (lf 8265042148516679974936) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453701) (lf 9371927884122838220872) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892553) (lf 1071957875511640072) (lf 1892553) (lf 1892553)) (node (lf 3391829) (lf 7674728336952530599984) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1410951ab85aa03828d4c32307091f463e888590fe612f28d3c06d054a03828d2c405096d467e0d68091233d468e2c6905ca3430bec86a519f821a467617d8718a33700dc051474781861d1c8ccc817107e18c28bec23d22f946562408061074e46528cbc061232b100c1f6517da2fa43328c5d18b0185464e42c87f309714646030840307e1463e26580e0a31b03f4145518b8e86448403f47498e92030a8c4c6df0ae1052e03081690295461e2fc820ea0a7163c8295185a2421fda8c1c73f018546062fc820aa2ff096416242138426089a8bed07505911de635f83408e771cec3bc4a4786b6291a8bdc05922f305f409b517780c208ec01d807aa2eb44843ca517382d203b411e829121a945c61c482c8a207163c25e50d580c2440c40b8779044a003c00290d4a20701843988753220543e687c822aa2df01840b4814c8f7f20f43df516d84b20b6286fc0150186437c38a4787902e1e1a8b5c1e3050d45a608991288fb71f0c3ed50f1a1e2030a8b3c05504ee45960f18208a2c71d040615053818612f4829873ea2c303ec16c515f85a60a1a8aed1210e71456e086814884970d2412550c380da430a8acc2a707011dfe3bf8852a22b218488a515786b60e2a3bfc8430efe09028aac86f0f6321843d851538e9e1daa3cec84d10c21e743e2515180b207841698208a29f1fec3e1873ca29b016409b473b902e1cea8a5c0fb04fa0b6286bc09701f609f486b51498d7e0d1a8a3c2a5045d451635b91438d9a2134430885ea2831e8489fc8430efd44f616f82ef0f4a1f3442b90aca1870a94861480990c2202289dc6952161213e428884ea2731d1c0615137a16a0bba35cc6b909ae152442684e90fff21843ff47c585be0bba3d7c38b0f8a1eba89ac4c90cc144ce16f82eca26306e41c2512f85c60d8c1a6512d89360382895c4a70b151c8607c8720a25301ac0de831502c1447616f911ca24f09343c1c0c321be1e0a3c0c8590f0144960279076a24701a4080842b01151dd64248774a2432124396511780ca08f488b511f80c6052a38cc0630e31447617690a30699446e43687aea2330bb485ad0b50d6d43fe3c190ff0589445e01c807aa22b1e74176473790b61cda824d0cb05891c9e33b86cd20922112372c7270dc9444e39390b6a213216c3c150f9a1f21dd2879c065221143c639f88590e691dc6074826305891c8604b90f08e3f1f6c06187210e911c4e3b887790e261c7c39487d921e544463a180c2a1e743cc03f510f90921f52886c779102e1f62885c799058944260ef8226a20f0e9c1f95105821a43da881c07b0006052282cc04f20b1440639b90ff90b61e4a87ec09d092a038287dd0fb018543de87b80c28e9f21243a750fb8e9e43e64248742a1ef1d1483581488e33030c3a187190e9e053a87ac0c30e8e0b1c3ccc71f0f3143ce00383ec8e9721643a550f1809602a286dc06321b543be031803b01da05a4876c07b2193030c86487288eb720f43ad50d1a1a21dc2875c1ab029143a6158832ea1cf21643b850e580d2020a871c8590fa1438606187430e321f541f5475781861d5c86fc85b0e81437606482d8a1b7043486cc0c30e861c643a7814aa1af015405447518ea220f43bb50d5829201ec869c74b21a3216439450cf8e3e1de2109c77901861c7c3a3420b84160074109418f8132063a0c9c099032543360ef82248327046c0c950cb81861e44864c8590e7d431e06480cb0709431603682b121870784117408980d20222435c01f0062082220fc051083d1c9e435872710bb2174366503d8132064a1bfc69520790df61bf80db06f9430606e8380a13f152484f47ad8dfe18ec37a47258e4a1eb2858d0b10f5d428e85187aea17f07ac0f6868ca17b1a5485b90bba16221aa85cc6970d6942de34a90a6a12b42543d750b5909a42ce430879c8e47213c39187c9071542c6393884b0d7142be15c838aa15b1a5435c50ab83ca00ca3e2c7270f8942a634e86e48f4f21b43d350a78d821b92852c86b214721b43cd506385de1e7e36690630f3d428616e82eea13f135c2744847908e19da84ec4cb0cc120064288800a1371a8437a5099901a208c3db50978ffa201e4368806a12b21b442550938e461eac18350918a4e423e33b880b10a2211a846c763211721443cf508985ae0b3c0705087855a095a842c55d088211d2841c593109e214440f50818d3a0d74182507f803600bc1ed507d83c609d412b507b8a0e1404092507980d203fc041507780d210b40445051876a414283ac77110b21e423ddc8590f7541ce381907186a61b6a837c06f0d5a0fea836c7d720d720f43a8506980de1274833c3fb0bba1794346506581a6036401948298d9a20a4831c85110c507960f281e70d19418625380e0a0bf157c23c505d890212ea408c8591021416e2af847ca0b301a42158086a0af01a407f8086a0ab01a42128086a0a721643f95051813a1274223504d813a0ebc826504f892e01bc20583ad07f5107e0348101083e021a826c461092a111a825c6cd0716217c43087c6a09321b442e504783d2095a822c6b70b7a2134413c861104d410e366878d108621922b4c55f0db514b636185690a5a123437050418be640ca81fc5470a4d40f635b86e32077212c81cc86d10d540de34c86b8a06b1b141718359069540ce0f482ab046d) (ReplayFast.packedGroup 6 0x10c22a80a2a21710b40435031a2161d4a816c03b00fd40ae2da91f08bdf17bc242848f205517be8188483205917ae2f585ef0d1949e613f86daa4ef1aac379527587720edc34652738fb60faa3c1c09305320d243c152718abe11d2937d0d1044d49b617d915b0ea20892935c49707f549a60738d70a4cf135c292526584b2082a931c1db22ee43441125261882e021292fc70d0731497620783faa4b71214411525980d606f407052578d22082a92ac3910db5494e35487010aee1bda928c65d0db5493e32486f2a49b09fc054524b82e644a400d90e4a49306f4153838f062a0dea923c6350c2d483614b81df01260194888877524194916243873ea487037c26952418e061bd291fc1c106f548f615381c1237948ee0e09060a4730e8c1f552378c6e038291ad1a507bd0c7e193831f0d19418615a9060a467169c30c52318ea208aa917c5c70d1948b616f834aa45744cc851834aa0ef058c83b522988460222913c031041d489688f9223a0d61c6a910c49709a5487e32d86daa43b0a0436d521b81fa11c405551c1a3821ca290cc2f5067d485e41187490e521f6c03f800707d5454e8a9911ea1ff03cc87f52158de20e12909d139107a18ba902d20506f548460118208a41f0964056520d844a0bd41bd520ba24201fa904c4a5240f0eb41fd51978356465a902c2b50de5480e1d183eca4031aa437951ff822605828fec1ab021a447a0f3c20903ce18628fdc3ad081e0f7a8fcc6f1056a0e0a87fc28f21fd47662e583dea38f0e1c1bd51c18e96052a8dfc3ad07bd46d63a7911ea1ff43fc12651a587660ec4346519f835e208a875c07b21a643aa8cdc7010d5215dc37951978e521d2c88f5189809a43928c1c77720d6053a8bec16921d545ce07e80a8a25f1ac4199511d8e9e053a194c3290d0a0cc2886d10d07d9444e086814e82db023c0b6421380ca084a87cc06521f11b9636086e4a0cf01bc833471f89121c7a883c29122f91c4e0338712a1df06948775069876a41a2125c0930495440e07891a4a1531214881503f812a46d2436c493231121a614e919e90cf122c88348658d82444a431c1a523b1218603491c690b701bc8e0485980de46fa0a5c1a5029521460d291729093120c8cb4847811e466a422c6c52239210e362912e86ff1b041bf48418d8242a203fc06100fd01ee030807a80fb018403e408180c20202294c6c30a5114963618524844b019411240a3811e028a126c09304990626048818887df019c1f743ed80ce0fb221ac09508690fae03383ea87e7019c1f943f180ce0fc2114c065045108b6032822c844f0194113422b80ca08aa0a7c063029d0536031814c8293018c0a44433812a10ca21bc095086d093e049824e8873025421c46e18d821b821a5c6c5069514ae361852a8a4f1b0c293483f8d8640fa1a8c6c506a10d3e362834e869b1b141a646e38d821b8a373c6c10dcd020e03580829073214442347ab90a21eaa419c86110891fb643087ec8f1721843c5476190c21d8238bc8490e2d208e42c91828e23216438847e190b220e23e6c8590fc11f2e3e687ca8f731f343dc47a58f9a1e923c7c7cd0f1d1d9e3e687669043208c410480d90462032401c82310051f7e41187de8ecb208c3b2482b908620ca3f8c8430fe11f7642187dc9033210c415467790da19da3e1c7c31081205e3e188188ff71f0c3fd4623902e188a41ec817107d205641e88148edb20f43b6471d90b61c7238ac85b0e291f3e42d87ce8edf216c3b746cd90d21b3242fc8670d99211642f86cc906f2194366483590c61b3233bc8450ced188e41b86228e3b20d431140158e3a005238dc71b00291c5e38b80148e2b1c5400a47118e2200528fbc349035a0a641b450cd80ca4332875c10d00c643aa8fac0f9009643928a3c06d228d421e04d9086a0fb026c83e4447813a111a058c097016102b604b80aca08301b4820422f80da08ba11bc06d046d08ce0368232846301b4118423580da08d212bc09b04ad411e04d904687f701bc1fd416180d60582042c0690109022e034808a8157025c05540a9812e02a2057c097015d173634885cc810f01a4043418d813206320c8c099032145a60b79168a0af013c82b505982024162819c06d206547ce38086daa3e316cc019472d8e5a21243ca82c88f1b210c3c651ef87120a4c1645171847a45c288bc0ef222d47b61a98282a3d71b6c8f4c67b0c31479e14980f307120b0a8f2c2390589456e0d6806505f6456a8f1c7f3097547862c591df89b615028eec6350f831bfc37c439d902e1f021cac39d0da60e523f4c7c30fd1020e0268082a3b7126c23c51d9821205940a451d7805e0f828eac099037646f28e9c607067d47460f091cf8566473603685e304611d160f0820e8187030c3a2883d102a15b23c1c783049d472e034804f010d472624c8660a38f17fc04351c58e8a030a8e1c023003a470620c8086a37f040c24b80e0a37b040c878c49901c105b687880a2810705b404147d581261c623a1c0c30e8621243ea9190a327438c394473f8186464c39f471f80c2025438f9194a37704340d58718a2fb01848be51b980b604f23a0c0c30fc61d028dbd15303ad46d61d38438a1f343e406150cd852e43328d9c103235d46c63e987e390b61f8a8d7c09b054603828d6c06101861cfc42c872900fe)) (q (ReplayFast.packedGroup 6 0x25c04d81951c5d39ae04b809b032e39aa799c09d013647aa4b4c54f10be20d440192b8927f027404d861f12d124967d38f3305f63e6a47dd27b11f5245e1838925120a245c0c3898f13020b8c04e8099026a0bbc3cd903926aa136c4d5854306c624fa7c7c4e91f070bbc7bbc7a510093dd672d82631f053dce04b809b0132395c7ba825d1eed245e7b9891711b607e44224f73922e2414068802901323dcc11788db03f23a927b9c259003200a41044917920a23ac48b836313564d1c9ac4f27812e026c1444ea59ee60bec7934935a6b60bec75281991c85245e1a98097013621140f98288860f4cd406880cf122e0c1c49a8f8f070a1c0c01393550d52058428c8905131e0b8c2a68187069a1edc40690930cce1a7c29389a90ac618ec3795093922e24d418380cf004e058428c890505c603447c7838526aa424c4c7535f806e01ea9aec7030ded4cd649a9334927f158c4204935860e245c01380cf02c224d428c893ea6b7025c04c8ebd0332396249fc90506b224fa49ac357060e245c01380cf02c24d6c27c851909fe1bdc49a535b8e121c0c49a535986a6025c00c809b005241cc4a1d293051124d64828363135523c641b88190b750c1e49a830706ae027404d88f112863afe32a861692871b64368839a920f025c04d80991cb6066475f48f1922e0c1c9a98943120e0d6c478494386b20d8c4a1535793220d8c47d535185120064014820ea68f1b648afc0970136457a4b4d23312d10c1e06780d1122e24d499a9347070a4d4416f93550a8a050c36288330d9a1ea43dc834d030e0c1c47d5355813a026426d85810a854d4649a8917266a4d440a182e3269d4d4e04e809b248d4d4636c8097013624048af88dea68f009c06781611d8a1b64368816f07310c1e34c83069f1f009c0678f8ea66f42cc8995335819e03441bd80271f1f058404b8ec502de4cd404c8f8e9d8b025c04c93371d89424e0a19092926b245c01380cf02c205c40bb9351004e033c0b084ff02e213e49a38917028623ec49a870d05c64d3c1ab83630dee26429a7c699269d24d648b88fb0d320b8c0a180d1019e025c1bd893506b20c1c99b834d0f621ea29a8c187012e026472f81991d854d3e18386b50e4b1c9442b5093830e0d3484987b29203027404d861f12014d3616f906290cb158c1b18864a697009c00c813ea69315942935347813a02648ef5345806e01f48ae8846920348cc480491791de009c0678161013a026428c89250d3213cc27c85130a86246c48989170aa6135c35a884d0ffe04d42744e67833206547335343907221c29a0c35305a60e7a960d2c110694cfe97684e6a67b1b641cf533b8c6a198299cc6b5109a209c419866b0b793b1676281991cc14cde0ca81971c694cd60cb8e8ea6670aac0f48230a663434c0a4532f854a4c9a996ca9115020f1c53b4267a16620cc13382f2a657217488d834a83df07bc0f8868ca653024c1479138a64f0784118532589120e9c1f991b108711c4603281db0e2149761d6925ca64712341d393218ba60fca98fc5d307e14c7604a848b10454c6e14e81b522214c6607780f11f5d02b607d827301594c5e0dc818ca62b1a6c3715313854609bc988c1e304ad259e0278084928b4c444a283c912cd4c461e583c5129d4c3e226844b1c6d450e8a190369d473a8c1f5430b894a1bca181c3030cd20c2a774c291052a3ba2986c2a706f54c2e7e68fe701de123486c530981360ab407053078212043471450d980c64362982c05d0b96083a981c05d00654c061688353014e0a1a97fc28f03ba096c12652fd81be0334118801d010d0f8e24e83e2a5f73adc27a8eb0a5f3069487d814ca5ef06e4156837a903f153c40f8592a5eb143c1ed47c9a1161f2281dc363206e40ec853497d8b4616f2439c82110e5050638486da8277050400d813a923f247c97a8765011e02440cf813512f9247e3db891ea5eb155c4be43e3876a0fea1ecc3d9003e0f8a979c7050db54bc602b846925df0ebc1ed52ed9006217a975c13509d54ba609a84eca5cf1ffc41385bb0ce2139a1a7c35b069d4b762ae86950b4e110429d92dd0c254b9631286e0a5c70564970c6b10a194b7e358832ca5bb18942b186e0a5b70b741ae8306a5b3110493d52d78f66422c3e252d58d62056419652d38cea0bba968c5630a794b3e40087b2a59b169c30952cb8aba110429d52c98aca14a2963c091012a4a84962c4d72587202c960c80109d14afe1568380a57b213435a52bb8e1a1b6a40fc81d103e1ffc95cc84f09d2199c35a52b785de19a435a52b589b614f248fc0910126247a8d5c2cd23554a862a492a0a567190407052b1826a067a957c4410cf6184a956d11b0ebd4aae4068528a5531b3433186b4a54f18d437a491f923e4a9616f8350a16342c41a852a38932134407052a189ae14aa898c2ad22614a7e03287d9221e433c888800b044d4a7604a848d10454a6e00d8208a53315742a0529780ae02aa94ac3ed232601fa433c06310ce41b40a752938d22083a948c5ad0c254a3e074844f008605b2946c03d08020fb4751d19300f93a8675185d31d4149a60769268a517012c0555289804240f2943c57f09b614ea942c1b702360632941c6a90de94a0607f905580a2415293fc1b105f6052293ec5cb08420f7293dc4db0ab615cc29d51f181d6) (q (ReplayFast.packedGroup 6 0x83c2fe86fd0d1e01a4329865f21361bcc277858111720dc49ad88cb26c636e411c8de2919701b40348dc91f9608fc7ce48b98cbe005c011820f00420bac34685a126ca231446588d5116a22e426b869f120d4d960108017027a01b4035936526c63d0476e816912254d960108017027a01ac0348d9b1b060594489535ba6b622329b1c23d04763ea29b0c21326bb004c1f9535b919a075445e535780d601a499ccf5b02d237ea95cc06f00d237dc943c23d1fe949be00b8023041d250e36b8942a45310b4045520b8e5e1f5c20183eb000e01f28f5d0d30299475e148929ea3530a4410947138e26089a889c1db21270a7c1135091a4161fda838c04b01f20212832c05124513ede83283fa9f3712941fd4f8f8bd24c9a7bdc6ff249d3de615891a89d3311a4730c3af088d396e35586f493570a540749110934342fc11747e7886a18b441e87e69333148c0c449918356444a4c2c063036644e24c0c4dd077a1a324bcc53720a125be14b822c92d706c40a749658aba10ec943496181f2021a15fc0670ba602540ef82bf044e2496492877a857f0afc49fc24d0f1224963e1862c857f0afc490cf7b0c59247609681351425244e09a889e921f01b4118802901c1241e2a686c305c6061c84849058c76240635386f291ff1ac434648e18c3a238247dc70f20e123e6026808891eb0564358851711cd23be33386691f1d23ae355837126b9239e26d853b07c61432470c3c70b75139633884e50b81237e220847a91b7169c128861488bf20dc3f8845e91a7151c2b2852490ff006c8eb487b80ae02c2430d0151bfe100480d43079b923f542008fd68493397409541e7a4de01fa099c553228904ae489812b11c223bc18380d1018a025c00c8029045e22ec0998219043a248443085f9123a08340fd8db91cde039479a80991ef202747db892110fe23bc06880cf011a0bec7d8838503561b7431d92b91f7504ce470809d012e006404d80291f9239dc7ec825d04be3f2c7ce865f041a172c23b8fdb1faa112c487412b83ce14440f381330256244c4758865013a025c04d809912d60284919887b0492263a43dc9a312d603440678097005600642ad8f9b13020f841c289ab07960d8c74c4249830e397a0f3c12b03ce09244758133060e0344067809d012e006404d8029013221ec23c855d131e061c9199353134608341c2822f11b607ec730892491270d5c3d6c6a70f5921ee04e809b0e4f194c30b443184c63a0a124c9130256079c124860311b625ac4c088eb0056006401489a307c208341e581fb1f6509264b589811342034c062802b003209244ac426783f6170a0f3c1e702660c1c06880cf004e006428c813923d6241a0f3c0d1005208ba099c12b120a04cc0f3424989a60f6c25983c52021079e47f8519112504ce4898133030e079c46f4133813a23ea095c307013a239c133872711fe23ec47c8557120221ec3628097011a026c04c81870d9a21743b388072542219447a80a10862396c721819f049204cc095922310c521962af909283cf027404b8019013602647c28e5f04be079c7bc472791ce099c362809d01361c9c4ba85572466266430f86cd0f4a4ce2393c8e71226234c04e8097013602643939233212625e44af861f0142156472f818712de3e6c29f886513091c9e473891311a6155c84982e30d321b1404e80970136026430b86190c4a1a1c2d085410e4e18840508e5f0c6a21740c39357132240e437148d391ce099c4b2855f0ab6151417186990d8a244c04e80970032026c01492330c32168410687270142234c7374727927e257c39384d712c125962a282e30d321b1404e809b12ea25942ae898909ae48cc30c89990b42187c3934965922625940508975013a025c0158019013648cc4cc83e107963a429acc80309cd4ce6100913284cf099c99c88f89127073c449533991ce099c2a986c52672187c8a15355909a40da99cc09d013648cc4bc426791ce244c133515f8c4a1b8a42fc833109a1aea133c55310be200c3628097004e006409a813f09d2199c35a8e3304ce213242fc6c510aa217c81b89009d873b0c0cb8e32922f454c0eb49138d7e245c489933922bd4d2e17793478f4a215c81b53399cba239e46f82e30d32239c09a91369d8b422c1774935812e006404d8029041e0a22483c9071d8a0d2449a53378b7a4cd640c87a0a2bf244c4708e5d86a6457a48dc2dd025a0bba489c6bf122e0c1c06880291cba23bc117933511761a6404e809b1226246c2a99233123a07ec99c5335813a026c30f92331239244e9a58913266a4cdc38788bb04b2006401486db0abe243c050820903f2025c04c8e57032a38aa99bc01900521a4494988d3026a32c299ac8bb04b20064014838d04123b140fc81351d4e0bec76752b9891a1d1a7bdc83d22713afe0cb8e2a9d4b0d8c1bf4e5d813a026c75f8e5c9cc3398412f8ea51ef539867218e5905f6398249ac097013224d47624e5d9cba1b6436880d1019e0e6c8f5d35307093dd63cf91329e671a4436d4e5d9cba1c347994f738d6a39ae99b884c9cbb025c04d8099072239ac7b98f75012e026412f825b1cb93dce1c6934b23d6241a735c38d0722096400c802904123dcc735934b23d70d2476248d383f208044695093813a025c26484789f37027404c85750a7d241e4838197120e) (ReplayFast.packedGroup 6 0x8246ebc25904fa211c74e421987fa1a4419880d7018e01bc036806b0b8a172c10c8f451fd63b8427b84ef00720424346814b0e9a41ac39b872f00f63e7c9c4833505b2096432e88471cf611cc93c487d8aba25ea10cc5cb0b8a1a44037806b0042008c10c8f6d1e7213dc277823b22ee1a34394887d1eba0c34175487d80be069c14e88791045086634885b700de017c0d2887d04b208648bb8fc71daa13dc2778109222e1a340a58fad0e9a1cdc4238dd71ce23ef4978898b012a3f0a6ebc30d071e0cfa10cc06f00be1ca4395874b0ede447c0a680090006003c08488231daa0864101487d81ae031c0378dd70e5245dc76a91171f5a0b6419a838f10fa3ef26ebc06f00be008c3a5911f029a002408482fb10463c2414b90871dd9375617a82ea9b8b1a543704daf8b5a17da6d3c4410c25164645a8405066205f445786bb109a1ffc093859109da227a6d0c27f05b1262e17d829d25f122d610f806900de386445a84b1096a220c0b1817d1b1201a4037806b1b3e0694084806d1b9e035c06a90d9053e0a741488e1b1c0637a4378838f0701240e0ca8dae916b01a40378095012238546d7853712f5220e198881b87fa147a3a0c17d0a3d087e25a84b30962100c10f870d0ca219741fe86ff116a262c40d87411105206e290806d00d601a402f8dd51b2e375c6e38537052a374404a83a708661fa40d287488e83136c290806b00d2206c29b87411b4e37146d0481b81ae0354037806b00d2389428685d30d621ab41c1881b12051d062908025002e0f7c2fc81a50e82174c0e989388e8301a402f8df11c3e0a4404a83a70e8210ca6e2c3a7264646c42194dbb86b642da6d2c29f0ba61f9e1d387e691070ffc20184b1096612d419880691105262e1fe84b50962100c1ff821f0da21bfc32888b501b20354036806b00d24ad48f0898b1b9a36747098dad053e36926dac1951b25369604881ab039e436a4c5c025002e11041ed48b581b20354036806b00d2017c2c58dd51b4a389414f85d312f636d404881ab1241087e1ff8403096212cc25a833100d2087c441cdf51c2201a41ff806b080636741fe851f02c605f49bb81a50212447c3a687e3110614840ca8dad0a6e3834443c3a70865220e034806b1b3a06940368dcd01b20354010858b110640f46d64883812221a486d8e01053e1bc4709421f880612c425984b507fa0cc4036806b00d2147c0b18e09043e37246fe8d9b11064dec2c0897b1b5622160d590da843f0ff419884b50962100c70486a90a3e058c012801707be172c2fc85c50d2201b4035806902fa371427785810d1a0b6c4bd821f1afe35e46bd8885034a21a486d8d85053e1bc46c8421f85b6009400b83fd07be172c2fc8403096212d4036806b00d2164410f8d971b2a221402281db116a364c0858887053e0a446d386551b3125ee06a9288916b035403580690042068c81e8d92910f017c8b187490e2a1f6c1f38886843f04240d2911f0eaa1f6c443821f01aa01b40348021032a40f46d4421f8212447c83582db110a087c86c488792f6269c1f986bb074e212c40392671315087e14e806900be0f9c111821b043e1c6c45a8045061a36ea442c0950122222c4428887254217442ea86c309ae423a6e2c06d00d601a402f86f31baa36946c78655034a04246f78dc5223e0a4443c90fa9c130cc428f8163004a005c1ef869107b601bc036806b00d24e2c6fe8dd51b4a05f46c7938f0db64e34704887d0d620ccc345850ca71f035403480210aba11cc81e937ca71b035c06a838d07014e2e06c80d50b1613bc012801707b6110406a8021031a4a629c4c02100460baa9c3c0d701aa0e341c1487d80be0bec14e887d25f14e1688a884c9b8b01b40348dd51b8a08e46f7538383fe44ca3cec79d0d754e0617d90f6a6ff4df46af81971af54df60cc81951ac1220e034808f012a220c6b584691bf14dee14f82911bfe19546f15295a6e637da7e8c013000a4a52198c6bf066122a622483e086630cc401080170a3204f2133c61f04cd0cc628a88a90662009400b937b1fa24dda9bdd37b0a32226a454c8a90a324dec198851500de009400b889b0806101430083df201922a628a88a921bf04d44a448a9a6f601a401280170a32227c30083df21be22a29bdc021002e058c35f813d11714dde037937726f3100c2028f0aa6ef01bc03493759b120ffc6c348b980d601a445c50df879237d20a2c147028a437a9b9c403080a40329b8c72921c60faa946d1770e52088c4114fd18c020f7a7e7c3a3251924de0ff89369f3f01bc03680691b9e3e7c11f8fce9f4301b40348dd31f4208fc7e8536fa66a0bb29b6d1750589460e09888c4866301ac034833102c61afc44888b9915a360c0358069116705946cd48ad82d205ac75648a5a30608b2448c021002e04f240dc06b00d2369417d8e088663145445686bd0d7e22e4036806b004a005c28c88a51166226c44f869b0a9e164c40d9039214e0d5c19888910c02223445483df043a0f247ea48ad8a3217f4456536b9042154c2c95369821243629b3c16902d63ad245cc6bf11714d9613782d8922704b4489535b9eee1f1245cc5151171241e037806b00d23d640b48df691731464037806d00d2009400b80230c020f7c10788b9202e3f6c6fd90111f72100411d88be9173005c01186a10c02)))) (q (q (ReplayFast.packedGroup 6 0x31c0378017011e025471c8f1508d202aa7adc06d00de3b84148829f1de6195478d4eef81b201bc04780951c723a6478a4d8f9dd61f7a6c2c7df1b1e3bac06a80c70042005c26480ab031a36126c7c3fd00de1f7c08680d9018e01ac26984611dd63ac478a81b3091601bc06c80c709a63bac2378e390d7e01a40378d89011e01ac758806d1dc2017c28f81631e46197c77947df80de1f7c7a248d98f4a0bca3efcf5b07fa23640348e090ca6197c3ef8db891b33bbc7ad83fd004a005c1ef83c11c123eb4300865f1196231446c88cd0d76153c6c74fad8a262242777cf5b07fa009400b83db08de1124086806d00d6017c7568edd1c6606cc01b80e51c123b4c11d8ed90cbe3bba7aecd831dfe100c7814f5b80d204341fe806d00d6017c7ae848f1f5a37ec7ad8fdb036638247dc9357007608ec076807b0e52438c3a5814d02960024008928d07e53eb67ae806908063db610f8d829ebb01bc7a2c21f1dfd3ce634586850a193c8e077823d05223c8641190d90e52000c03d4f1f880a350278cc5d322253c4e0ef82129e234cd42e14f0d852e43ca780c23b24c53be62af83da9deb031c00b80aa9db30a440ed82631db13b9e063801701513b660b680a307d21ce4766c775044d3b26020816c92ef08e48d4495da16a42824a2c025002e1a441ef481b928a25741e389768bab42d43e2459984763ee2086c21f02190be642690b3214104362ea810d00de0be478b859900de01a46c4937700da3b841fe8e0910363b522ccc10d00de01a46c482f91e2e03c49bb8cbf1e3201ac758806d1dc217541fe8025002e16542cc81a502d238241ef8ed50db616dc01d81db047645dc395872f0ede1db410181d71d6f09641c383549b1f21343ff84ec85f301bc0868f190b2e0be26c2c06f18e33b240cb8e3885f31754086806900de36240368ee10cbe3614779410d85f210042ea83fd021a1cec6384d85847a2332638c40108063c3c6388dd71dad31c60368ee5103708ec466410d87fa0be4200840300da01ac02f8025002e206c7918ee71d6e3c4428992f51c1205a42308ed901da45dc43b927b1e3e00ec0ed872b12f60e9c766810d0e29206e036806b0ae6165c75a8ee51e1e382476b897b1d9603b49b3810d0fcf47048bb42f985f2144419842f98baa01a46c787e70a262674444816318e201b46bf806b1af2035c06a805f0602206c6c68483034a03d44c592f905f2361417a92151b21206e0b18ee88fcf01a40368d7f00d635e46378d83103615dc2b985950b2e16646c681a501ea120c180897b0db635ec048810d10d21c646c282f5270d0c06034806d1afe0a7c1488d910caa360217cc5d3053e444488783f300220eac1d4871906020be435a8677109517562c682190fce0cc42ea881b02c601a46c68ee980d601a46bc81a500da35fc0378d8900be197c3298d811b223ba407984910ba639941f9800d00224362732c7d7221e41ac8888009223d17562c687e700de01a42ea8eeb1bed1756448833104321f9c2ea806d00d205f46fd8dc91b72194c6ff85d31cca17e493745d58fce1754329865f1dd61f7e036806b00d237246cd8dff1bc6076c0d284910ba608e4079887923511d063ef88548bab01a410c8dfb07fa0cc43a045d18cba1b6c1c88346821f0a4402f9163227246a438a90cf0baa17440878111044a19dc0a2884b0d6a22ba776c53720791f9e3f38eed1dd705f44484ec18b4616ea75cc29d2341399673289a6903f42cc17947e784320cc43f3806f1e2e197c779806d1dc208f440f4da588ca38e240fc8d90d76215441085930a9e23123f3c21907fa100439d8f0f00da3b941988e091dae08ec40f473b81b2031c26986531b4a01b476f8f130ba60a7c24884490e761f9c786473b80da3b7c32f8ef1047a03bc789829f0892035c01184651c6e023c76082571dd60974879873b108d3696224865f08c211bc6d28eb89d8303540108259031a3bd471881971d813bd6035805f01de08f41489049058a1e4c39b88471dc706947134eb980da01ac02f8edb1d523b8c71680ef1dd2122401b8eb904b206940b64eb981ae008c12b86169b4b01ac02f8da51d723be47908e4101de08f41488169034a02542448eb3806e43b26d2c06b00d2017c2488da524d23acc77a8e3b02d2069411e808f006e01ec89089aa9ddb08641fe80d9018e01bc036821f1e063bfc76e84d30802112477e84610ca63c047838da58912369274ec1630a3d39c60b48f569ccb1aec9b588549c4b01bc0368401007a3f5c7fa829f01da01ec398879903a60b2270dd0171c2b10048084e09804a005c8ec48cba6c6232a40fc8d9103e23126f7d1d7001a0fca6eac06f00da3f5c32f92b8843f008400b813e84330ff4198806f00da01ac03480250042005c01184b5043e08646988df71fae3d6480c93730a3e0f7c0b184f709de17142e581a50d1a3ed48bb87290e9637540a64dd78b9649ba45ac199032a3992441c74b029108661fe83310e82086445a821f00d616460b5816925f5086645a8405043e12c425984b507fa01bc036806b004a005c0118591110608641ef93771ec63f84084814b0e9a41ac39b872f22ee445c7df8ffd1bae083210ccdef07fa009400b821907b537be202806f00da01ac00b802326ee3d8c7f0810902961d3483587370e5e45dc88b8fbf1ffa) (q (ReplayFast.packedGroup 6 0x2542408f8d1c9b445c14890c89c4b0d6c85e4def81ae03541bd4d91833201ca6bdc0d500de01ac0108d7b034a068c0c68f2c90fb21f490f4d7b920601cc1fe80d901aa031c03780211b22134c6bd8def1c4a393490f855d207a22d238bc74f0212218c10b87169c9b01bc0cc8ca49c4b036406383fd09a605ac037806b00be1194238921f19a6352c04a865f0ca6348c6a8848d1e4537be06c80c707fa134c037807300da34340cc8e7b1bab11c490f4d7b920601cc037806d1af6375432f806f1bde08f40cc8e8c9bdf05ac076803901ae0354037806b00be01ec39487310e961e640cc8e4d1d1a218c8f7829105920bd48e38e9a9bab066473d4da58212052a6bdc0d9018e0ff46c884d3120601cc23784651af5368606b80c71b4116762cd859c9b47005c9084d91920601cc06a806f004236440c688b49b23065406a80c70042005c055855f08de11946bd8d9124f640f26c8c06f19ca16726bdc0c7002e02a40ca816b01da00e406a806f00da01ac02f802104f20a040c68f971efa3e1c7c98f811e5a0e948bb8109057e1caa481c90300e508662c78218920701a403780d5004206344814d79818e005c13b80a8857f024c0ef871484431b741c1414581aa00840c6410d804a005c77c4073844205146bc807307fa1afc7758e9d1dd101ce06c8145018e0ff46bc84d3044201cc086806f00da01ac034805f002e31fc6fb8dc91b3637d424781b30746194c32f937b10c2378c2e983f30fb635ec6b5921b08ca487c6fc8ee7057e09e46ed4d79844201cc03780691af237dc6fa83ff1bf535e603982211af1363e1ff8dd29b1335cc1ff8d6c9b0f379c1ff8dec9af7023c14880e90e9105161108069028a3db2483d3171b550516110806f00d205147758d888b3b167436d414580e608840a28021002e166c8bc89068e7701ac0348d9d06030ffc6d14145821a01cc11083010e76051436d859d1af33bac483481b87fa206a483c06926ee3632180c0690042005c8bc8c6e828b01ac0348145043e35e20a2c48f0352051448386d90dae01a402f801700461afc7758d5f0602082404780e711f647141a3833f20d6058c17a814c920f005c0118281041105162b186d90da6167c24781a9018e005c0a284c90155051636c86d30b3e051432f8069043e36020a2c06901e60a440a28eeb1b0d051606a806900be00841d1821f031a35f46af8d7b03b6012404791bb028a436a39dc22100da01a46e48eeb1afd0886037806d04421cec7eb8eeb1dc11cee110810d00de363c39d81a91e8a16742cd806f00d63bac65f8eb10db6241c1aa8cbf07260e347798d8b1e11241e037806b1d6205a47ad8cbf01da035c06a88fb0cbe3bcc11e885123420bd41bd8f088e77363c1fe873b007a0884086806f00be03b40d48d911baa241c329865f00f6406c712872909260a7c44488229b2306a407680d9018e134c037806b00be3bac75881691eb6194c32f8f1b1de6124c11e807b0e524c744118f15011e36926c7c73b080a088403790171dd63c5a6c5c2fb10a13616356850c8fbf098c051473b80de01cc110900d1dd63c2a110c221080201cc035873b02d23aba39dc22102c62242110c40308020434247807300de01b4034805f0fbe06cc1108e1b1faa194c32f88611fe6174c077823d1bde3c8a110c3fd00e61004201822102fa144c39d422187fa01cc20084030442361426488911e1d3616448873b8e763c3a662c56d102e1d523efc06b1eae3bac757422188061004039810d07fa0364063806f044222440be851309a6386a110c48f00da01ac02f8f0f1d5e3b7c0d9865f1dea3bc471b8169011e3c8a039c3fd004a005c1ed87df0042005c8bc8072821f01b403480f51ba501ce6c7810f00d201cc2648d8c80e71f7c35f810d1b0a363c08782210366157c224848f07fa25140368d8b1b223a9c23784691dca331477b8f1d012a0e9c0394ea780da017c71e8e2d1c62118471d809502d23c8a6c8c3fd128a123c224855f044206cc6c584c91daa3bda6c5cf250726197c71e803701ca3bba110c449091e01ac75a846f1c4e06a4110865f1d55088603580691af2039401b806d1d52017c00b8023047a0a4476c816d1b223a9a087cd8f021a361424787df07fa25141e0806d00d6362c35f873b1d6a3b9466281b31dae38f423984691e3a0e9c7928ef7012a01ce148823d01de017c791911102c601cc887810f07e6003c11087189e4b035c063839305b2197493c4ed787fa25141e0873b089200dc0728ed51dee3b5c777839387264952777c06d1dca035c063805f05b2195412c8f25053e05b276bc0d50042157481e81971d953b56072803700da3b9402f8017004608f41488ed902da3b5c6c8c2590b9608326c5c069091e01ac6c68d791daa118423781b31b16357c034806d1afe017c329865f1b223604991910f13553b5604780951abe11a46c54d8f9b0a100c0868449091e363c034830100d635e40d980d900be03d425d87f310224c74411856d1b16023c2908e991abd363e2c7810c9b0b04340378d851b1e3c5c2c7806f00d236247ad806b1d6206cc24280f100da3b841fe805f004a005c7d68eef0e921fec76a83dd089212ea76ac5cb1daa08ec8774fc38e921fec25d4fad8a4201bc0348d891eb601ac75881b3090a03c402f8fad01853ef60ed82249f5b) (ReplayFast.packedGroup 6 0x231424483a7057e37346f38e01052206940799380857f011c084806d00d2017c0d28d791bca371c93f82fb053a1d3487b8715057e039c0ed8dd91ad2459c6db4d79821201b403489171b960a4c48349178212269a462c06d00d2017c6e88deb1c0a0694079829105f643dc24886531c3d166e48187e703a222040b18073021201b4034805f0046166c6e88e0d034a0e8c02388c50e2a0afc0ed8ddf1b82421c13b81991ae1166e43b89030fce01cc06b80d5018e017c00b8489074e166c1c68917015611241bd82f51db21d3443149a7834a37e2483c1a5120d245e06a8021031a3b5a43ec2090b99166e48187e703a22204056816300e60ff406c80c700d221f42cd84d308f61574445c97b26f9166e2cd921f00d21a44641847b103521f6244810900da01a4445887d0b2e16746458c7918fa23560d98df890fb0ff406c80c700d2134c23881a5122e23540798c7d10f9245e0368069243e31e41488c7c91ab122486c488b87fa235403680690b2e16746458c7918fa31d40d9888a91ab0364063806d00d2134c238921f18f231f463a81a5111703cc14890da9103024404780d500d20084440818d1ac122060488095018e01a400b8145015611946d841d18fce240c03481d1012205146d983ff1b5907460e889030fce35ec03481a502c601cc084805f118a222c70788810746011c15f488180d2017c7078de10746011c38a81db1b8609d46d141d192061f9c6bd8069015a361c43b81a502c601cc084805f1116383c1d1804703a2220446282bf0e2a06646f081db1b1235e46e1488180d2024c04888811bc236cc38683350cc20e6c31a913083a301a41c481d11c0d234637f86f2918b1d3488f488b92061f9c03480ad1b0e058c039810900420ffc10c888b071238040ca93171b59222e07981a5122d1c5e17a92f683a301a40108195262e36ca056c7e710ee240c039865f015a01a41c88da103323622056c90300d21f9c03988770cbe195446a84911af6174c0d281630212005c0e88e0f190603d410c92510e2e024c04788891bba35b42af80ac8e2f0a7c06b80d500d2017c87b874905ea0bec3e18e01044318c41c7822083a3240c03487e700e621dc32f865511aa12446bd85d30d7e0ae40b1810907fe0e8c6449251111617e438b81d11d5e1c6e83683f283a3240c1ff87e700d238842ca81d111a20f24462471780d2005c049808f012a37846b98e1d08d602b20e8c073008e240c1d18491053e06943f3816300be1c6c38b899d03a2444246ace2307fe384a445c9030fce01cc43b865f1af61afc0d280690572058c084805f0922174c14f888b11aa269c38d8e0f01ea436238dc29f0ba6124408483a3008e1c5c41d8631215a214c89f824503b61c6c8358eaf24fe42f26bdc06d00d2363c6e647e78fce240c200807302c60ff406c80c71af6166c269846d08e239cc73d8e689af71f9c481840100e6058c6bd8e7b1b4a197c7548073028a06547c54da59cf610047348e7b01da3694835872f033245dc32f8dd71cd939a60cc865f1d1535ee3f38903080201cc0b1887707fa144c6bd8e7301b2031c2698461034a01b4329865f1d0239a40cc8e749cd301b473f8e791cd13a0624884891fd939fe04780951cf939e6036829503323a02734c0ed007201b402f9111224206646eb807b047e39a2739c06d033239e26bdc0d9018e134c0d2810900da11bc2328d0b1fc6194c79280951fce3f3414a930a8fcf240c201840100e600e443b816307fa01b476f8ee101da1f9c7398fe51af601ec7928dd71f4139ce07683fd0802100c76f8e7b1ce635ec8bb8f251f5d39ce1fe840108063b7c0848dd71e4a3a9c7ff47e78802100c3f381991bae3a7a3f3c109033203b4201806d1cfe1f9c7394ee182c6240c201807302120ff47708eab029603b401c806d20d61cbc0cc807b1cfe08ec7048e729dc3240c201840100e603540108ee10aba40f40ca8f949dcb1ffc2734ee1920610042018073018e005c05581991d3d3b7e4a28d449daf01a49be4ed588ca35b26fcc291120f03cc86c48cb8dfe1b6a43bc073024e22e446580691bf237ec481848300e601ac6cd8109024e060443b81a501ea46d4034806b1b3606940368dc900be0084888829d032a241c6f94df9919637e476a87550fb6240c0348df5074601b46e4806f0ca6218424893209dab01a4465807300d63ad46cd4df980d201ac4658d9b12063b5422484611bf212241d38ed90e9a3b5c0d581451b553b663f184349daf232c034807300d63ac46cd4ed587fa386e012801707b5232e46580ef01ca240c20184011c363fdc7f98ea91d11386e32f88cb01ca240c20183fd018e01bc00b8e1b1a663a5c755865d249a1b6a755c025002e11cc1ed48cb9206100c037806d1d56232c70d8fdb22ee375c7dc48cb80e63aac481840100da232c7ea91170cbe3fca465c07300723aac03d865f1bae232a75ac1a51d63042488f4eab80e601ac7558195028a3ca2757c1b3223d3aae6bd80729d53031c00b846f015539ee0848ea68433163410c4d7b82124702481cd7b00e603540378021032a240c0c68f989207008406a8073120610140c68e7a9d4f470488b4e9b804a005c2ae83da9d1b157423c4e7b832a05ac076806f018e01b4035805f002e339445a8f811f223cb47c980ab034a11cc2348f971e4a))) (q (ReplayFast.packedGroup 6 0x382e244903e90db06d44364da183d636826b0c05d1ac1245e2408916911b06ec4464e0983763bb2086c0fb0219381638693409bf306f47bc4df186ba21026f7c1c123f137ae2a492c69bcb03fc925486380c6218a6f0c0ff10b5211e07288469b671c0c6d9473b8bbe1cea6efc2ad20f9377637f890492c3012c4b04dd98dfa426a6ebc2ab208d1c4e2e987129ba3024404992a49b8f129c15780e09b8342341774db78d8a20da135c20104d536d60f0822e9b670dc472d4db183f6187c4be4dad854a08d26d4c02d0036083a6d2c6a92481368618782329b3307841194d959046364600683ea9b1f1a2c1974d89a1a601f26c3c0fd015d35ee12d91e68e273f443894d79894e0704378858a92df077c4b74d778b024ad26bac059027d35ce09a8bee94eb0f2c1e48a749ae3312c1e58c2e9ad301a407c90609acf05d421490709acb076c14e82249ac703e49454d6184de269e2e581e3041925ee075848702d925de2d8803284331a5410c49458e1a198248bc3a5089610ca481c5e11f3523560918539207923161c0927706f5223624f85370b15222e2d9843f0c25222601c80ef00f521de00f81368e771a0433d8687217e1bae1528230821b09cc085c057015103661d1848323e21ce4063d10f07d502b60288425010901ce07f922880bf174c84940258216043403580ad10ee240c03983fd1116100420188c5004a017c063921f11a9031e035855d12f6031c2368e4b032e3caa063c06b11a9017e01283fd00be3aac238873a80bf0ff420088c5243e11241fe8401118a05ac076840300d6036406a806d00be1cec7a384691e4a1b6c7b78f51012a12241d38291222e1ca43e688230866069c0d485211ebe3dc4375858a804b0ff40b580ed080600e403580d9018e01b4012801709a61cec7a383dd0b6e172c79d823b03b645dc395876f0332080c9078e508ba306a40d390bc821702b44818073021610042e8410b90ee02b4481807311121b6436b806b024e01b401c8403111a1cec7a38dd71e7608ec9b380ed22ee1ca40858f511e4a23560cc8e508217439c035806d1e8e076c148822707ce0514798809102161c42446c88d00d63aa4036865f1bae194c46a8917047608fc79f491782d603b401c806d00d601ec39490e70332391c78c8e5491ab01ac0cc8e44911b01ac06b806d1e8605ac32f86531e9e3da411e8291222e174c39490e721e6444c7a5907d1e6d04360568877120601cc1fe810d11161004446859d118b01ac4a28cd0911b10042cb80d701aa01b4035888d017a02cc0b581a703523d9c7b08f490cbe375c1c6837b1ea63cf417a823d24c52236200859700da01ac02f80ed02d6066444688c51ece3d0c247865f028a3d3c7958291222e024486448c580d601b402f8ea908c2391c7298e4f0cbe123c04a8e4d1c912236063806b004a005c05592f51c95222e056888980e617460358069028a36d2086c0ad111201ac03489030e7604346eb8d94821b01ac056806911120ff443b89030e76251408686bf00e6144c2e88d9900da365c11c9183111922261fe8903015a1cec0358073024e01b4012801708063d1c9b380ed07b638242248f3b22ee1ca43e681991ca24bc47b78489074e10d239dc06b0e7610042018f6491030ffc71047e78a92135c27342bf909a152426b8ee4843342ec37040ad815a244c03941d183b625da087ced90fe902b603983fd00d21f9c056810f013e074474d888a83a301cc48188770fce074405682bf021e027c25583fd004a005c23c83da821f240c03988770fce02b40e882bf090612ac1fe894500da01a410c810f1ba2359404a8eab11023c946e3488180d201b40d281630212008486c82931b96065498b8da88433144c481807310ee1f9c05681d1057e120c0b1810900be14640d280f50432447c444899d0e9e262c86c876b0522075c2cdc7230d750afe0cc8163021201b403482bf1d5235c46b280950912197c4d38d68857f0ff44a280691ae63aac15f8f251bd90afe0348e1d091202540368dd302c6245a0e8c0ad07fa009400b83db07fa02b40e889450fce21dc039844908ce11a415f859b03321f9c481806d00d2017c6b98d65090603d410c81a50caa3f0c14f8d768b370e4c06b80c700d2024c0478d6724a209c416c42bf815a11a41fe87e700da01a415f808f1aca35a47048d63047221e215fc0ad08d20ff40e887e702c601cc084890300da01a46c88d731aca35a424189a683a3118470d40ad8fce21dc0b18073120602b40e888810b360afc1fe80d9018e134c2328069118a12440cc86531aed231606c80c709a611940d2806d00d206646b28d69052203cc9b4481b8cfa19e428642bf82c6220415f81090b2e358446a881b118a1a442ce48d580d2119446a848f033235d246ac06911aa06646b448d5821201b403481991aca23546ba48c5818e005c05588c49ac3069403680691b9a379c708829101e6123c86c48c581b20094223838d0dae206c76b85a71bde14e418b830d0d190afe08483fd118a0e8c15f80bf016e12448a98d791ac201a43298df09af301a43298e0a9ac3036406a80c700d200841c481d70b1a06640ca818d09a611946b048c582120ff406c80c700d2379c70081a501e60e248a981d70b1a066476a84d28b37240c3f381d1110202b40b18073021201b4034805f0b36) (q (ReplayFast.packedGroup 6 0x37b47ff840120013bce779838925894ece2e98aaaa72b1abc9cd868ca7034e049ca4a5586b62c12524ca5314ca0d645394a4794aa291c5245387a7464b329b1d3871b724d8c7ce424183f209029d8c1f922654ebe5df835b17014eb6197811f0d194eae54b87e7153d4ea606580c907014e9e27784f703c94e963588eeaa747186431c8256a7431f9c577539f969645129cdc2e727354e76188868ca72713fc279868ca70f4e4c9c3539b85d200ca9ccc49909a529561ae836314a94e5e15982309e470194791539596b60d8c58d5393847e08e46e453918d62137c174868ca71f158c10c46e78dce4c5462d856518c52ed65d58bb5078a2f029c6c2df1e114e2e8998b8297b71ac4345832a97974b8c28f42bf97ba2f6c5e08bcb057e42e29c4c35b069527a61ac89e8a70f3f2c9b18de2a70b2d4c1b18b12a7030d741ad8b0ea6fb057c970537b86b60d2c8aa86e6a6ef2f242b28bd0a6d7045c08c868ca6cf0ba419543bf89ba0efa795d13306b63caa9acc2df05ba2c2a735ce6b21594d5e10e90808f07077c3c15183954608746314f658af2057c2864f638402460a788cf1105d936767b28d9d08063d8a817c201205d4d2e50f854b14194d2606580c907054d061008afea66f2d2c35a5321854e0e0a98fc35d07154bee1e592faa63715dc6ee4fed84023fb2985d14f097549f693e885c8f1f1e3c13652fb87922f9a97cc70d07354bd63869089073d40a681485bc92ef1ab434685af8b5e25da979c0f50e7d0d160b18344a5db0b7434e883884d30ae413452eb81ee12e296ac6ff0de94b4e37f8e5a9eef3ddc27552c9a4fa1e6a81dc201207546d60ff91b4a58f199c41f4f15906a418c4008f14a58b163c803478f8f1e20ba95cc3c90fcd4ade10e85d6a55307e453d528d81ba134a945c4dd0d194a262fc8c4aa4fb201c2934f8382623e0c84f52798956158c2c952778262427a937c33525a949b629392698ac61bda933c5631bb93c2e2d08f0aa4c7420c35a512f82b244ba1edc01d00620f6a92ac667267d486e90d87a505da19bc3349144a4a3135c9a4524d8d321a5c59c524b857a0e2a920cc5509ae310a44dc02511352d2e34a86990d2e2d2a90dc8572551484634888caa14b4294177510580c64412907c1f905d9482e0f99118a3f307e47d64fcd8dfa3f32782cf050cc619bc89b502f9ff242b2814c66926dd3886814902f080238828f7ceef0d75479e0508dc0947f08040ff8a3ea3b308040ff8a42a3af154c2a68c54a37712cc2c951b5840228f26e0c2dd025a37040cf4c318d2a1a5c61851a183f22a828c1d33705e545e62a985591849454e2a985591851441e61f8ae51b622a3a87dc20120c143ce2a6855318691c8e39186b6a1b71894864c2b90cc142ee84190aca163187c41950a9a6b220b251ac20103fe28d24b4c13512d1426e11785f6a12b01741ef50938d2e4512847c1311ca942362ab8f70a0c307e454850479f0613b281dc1ff1489406e00e9146a033168c34b904492fb1e8440c897ca01b154c6204ff9909a42cc176867320893fb60ff8a3a9fd704b45084f619ec240da7f3c6c10d993f8e09d8cb09fa313242cf4fcd8d421bca7e3c4ab0c4a19827d7c05501613eb616e82ec91b3236436643bd8062007c1de487d82060b621dec3bd075e21f27d0c5cd0c060f6a7ccc5570aa6156460a4f9780aa02aa7cac55918353e36416882f0f4a200c7c682f09f270ae41414f9189b64b827c6c67509d523be09a88ef1ea53e2e0f982ec9f0f125425086609f0307fc4be4f7d8f461e9440186cd0cda13aa7bcd2d309d53dc609a8e549edf4bb42764e5591de39527b6c13525813da6599835d18793d9e41485bc9ec30b749c2494187121b7c4a04f5f8f8a0bbc16e8b0c9447074c0e68a229eb709c43304f539dde1ad27a8c2db1e113d3e33390a69e971aa43464f4986a60502736c6fd1cd93d1e0128954925300944944f45830e4a927a1c101010d21de01788768e0f1a3c38386da9e7f0d1c6784f3d8d3a0d743714f3ba356198279bc7030de53cc635685f69e5b04d489e4f2ba14648b2794c6c526993c961ad90ad212a48b278ec6a70bed3c6e85286e2832706dc0c94e558d6a213485987ff1ca93c5633a84e89e1707cc1e085cc9e134e1435d4f07909e1aea782c833106a213484592b69df3200c2754ef7a58a3bb277ac51902753bce7fb858f1ff13bc6856813503fe3bbe40f884c9ddb135c4694eeb89be1a32774d2eb0cea3a02773c35721793b9626f81249dc3159485e480ba116202a76fc68f25e51ae609786b89db3007c1074ed78e16167a0a0c68f02813b5695290a322653b163d7922c85f30be481b4eab85ba04d49a54ea987ae081c2e64ea79df63c1c36f8f049d3f3b143d94e9b85a62512745c13525ad3a0609a82ee9cff018c97c4e7b86b6211273cc13505e527c60e789f09ceb13b47bb82f2929300944a44e7381b60632736c6a10ded39a608a813e9cab4b4c2744e5385be42c2728c6c10d2a4512727c69d2075393602e927c8f0706b43c14e4b81e2482a4d5c08f1355392607b82c89c8f019498d48678366219a722c29d24d91c7e078871e9c4703bc8834d69812e35a23efc0410fbd26660d7899891bf157446f4e1f89224c7a70ec5472591092e14c824a9c2703d48544e0f81e647ba706c48d0871) (ReplayFast.packedGroup 6 0x2cf45c18359178129be51a8a6ea9d71b043628b6ca9d303fca73c17f01154e9e9d38208a9cb03fca71c051010d538607f808aa8c3119c297946084230f7c0188210a9bf007401883dea9bb061c73d5489826a52224afc5570ab2154c4af886512e9536e0968f049f070b7c7c154d98d364b929e8c0d3019e027404c93d0a9af0a6487b4ebfa13214aa75dcebf1d7531c6887942c916b22d463854d5813a026c30c54d38fb651caa68d11b28293bbe0ff8eef21593d6e36986351eb6508aa67c031005e0baaa66c5530aae2deaa65c553177153263659484a98f15342a98b84a98b154c2a68bc2a987026c04e923285c31604900412985c204a417754c18aa620caa5fc5e90c1145768ae8846a97b100c67b54bb8ac64b2a4e9c13513a552e621e8612a96752cc6698cd101e23f3a88ac0290136006404b8943025519ce41391150ce616faa5bc61d1ff152d607880ef1a4d52ce66b865f1999489e67d865f19dd08a60ed823b0451468602e922707bd2bde51f91a115ed52b633982eca1f743ec34894ad147543ee34890faa963066465154af8332327a6f0c6d7083237844b08286a95b07fc57354ab826a285a8c9d19328594b9e30f92e6a953070498454a7853e0a4469554a58026089aa51c46907c152862379296a93f168c478549d81e25032a4dc13517e552662c38f7aa92f04d462154958d2246faa49c1351895432e07b90caa9231abc199548f8b5a1852a46c1ff1cd54ade34f92b6a91716b43218614a06b0d6481a838b1f27091c7c954898aae418a915c2df24554b9e1008ff8a57b4b9c95e431d8d1a17dc85f82b1063a08baa43c187108952160ff8ff8a74b4e9401954838d52162437b472586c61a64a09872521595206253849f252151fe26d93b6a8270874a09547d89e62682a2dd457047e516a817c6950c3e40ba6e2c5651b8951ee36c8286a8f32b040ff8a32a8ef0d8c171834aa7b716b49ed5271899249c2a3ac633252151b60cc946c9cb306640ca8e588e2712443895473834e03d43a449958d3e08744ca52c78aca40e440392c70dc151c62ab8832a8df06540cc8c949cc706540cc8e629d7b3af47164ec7832e3b1a75ec1971d7951b60ca8e5ea8d707fc0fc8ab6a8af00eca2b5469807601f2a33c23d1d45519611a8231063642fa12ac64704aa1852a31c1ef04ad518624f8e60a8bf07a48e643b387660f72a2ec1ef210d516e8ba82c2a8b3177c3465457847e01eaa2ac03700f9514e171834ca8a306ec0c6544fa1460d32865c295219639228dbc1a5289a46dc0a4544d82ca38caa25c1e9055608baa21c04d02792f4e0068013042528a65148bd3039e27da514c1d3039a28a2911c493090e164a184c3092886018c911544988824a62814c2b304693fe67fc866520513fe67fc86b6a88f155c72a536d81de4db403f5445890212e2108c05d0421510e18283090362447a9a1d343214d510635486f30b0250fe24f8446a87b3e1c31b8612a87718dc30a543986de0e52a1bc5591ca14be61a982d325f150d602e93c0a31701848c554338bd24972a18c1b31d6143c60808069038243c2a17c09b05560382a16c489074e0faa0f8c25703e2184aa15c11b1c1150a60d9814ea84f03f424a84650156007c22354258b4e1852a11c6350c2949a61ab9268a84303bc03f541f8a9e3952a0ec3592829443624881db2219506e2178612a83304d4850541785ba5012a0ac2df0699504e1718304a81f060c421499d839e22ba4cdc55709d9253636282df0ced24666e485d31bed23364668919133a0094303894c932b0b8c1ac8304923300944a68603132a503c4cd86970d6e213485993831231504631a92cca81f00942ff894c9f3f0ae40f982391f3d392614a8e489d6b059475a45ef8ac617ba879c55721e535a60e08d688fbf03a43ef53e18ab64f824c5c065131543de03190f69ccb018c732510d8ba6443402f540d880a00f403e4ea38eee1cbc03d8005044d392e0b48e4b080641ac0a5801100063a8aa05c091110921ce2c98873214d0b2e16882cb01c104e602d907f0271193e353864f0de9502609a87c4a80f0b7ca02c12d226d4ace31f92b28af715ec7bd540386ea0dcc07054018aca21029ffc05101114ff630a8dd70bed4fee04b809d08f54fe604c809d0a814fde0ae832ea74b4e6c9d253f5862e1a329f9c68b25bd4fc626b84ea939b0d6c4e653ef83820e029f6c49509a54fae1188328a00340045ee53bd9fa608ec6f945ab8b564ef29f4c5a70b994f9e1378660a5171ac494553e58c4a3c6e1ad8f1b22654f8e31c93cf0cc14f862b992b491671a5c85a48ad915a22cc6c153df85be4f5a9eec513068d07f60fe9132a7b718cc30a53d9848e48b2775c6ad1dd510c67f784311f494f0604e93c0a7af0d6c1a653d5818a034416c512f865644bc1a353d3a73623fe26d88fea7a3478429f53c981be4f229e7c2a3055218529e6c2a304ad4a36064928ca7970af412250dd81b643729e4c0cd05b14f1e0db811b02c14f1606580df09a619829e1c1b920794a6e016929aa7830ebc01953bf875e3e1c22353bd803a00c47d053bb951e087462053b985a60a2a2f7c48b0bdd4ede1dd84469def151c77b53b5856208c296dc4a307f54b1634e92daa0032e6c1ac8b4c9fff169c966861903c64e8a5dac44525990afe5da82be9bdb))))) (q (q (q (ReplayFast.packedGroup 6 0xec348823b03b6444c3b990e70e6e1dbc3948847040645dc224812d078e058c1ec813b1979059e347869107fa182432a802301560b4c0788405080632b42568e4502c60d1c4548d312372545c27e8167199d391634786910c1245dc72285e91a620d1c0be8f3f833232fa722c68f1a0a0d1c0be8199196512b6201840507fa1a4412c87290e56204439b8847089212cc256844d07b2350c6a0849d20a201bc27a81250a42351c0d0856c995b173c4a18cad194a058c2f48c9b047645dc868911291531a3c4544cfd9a8a113c6a94c95a7b618224bdc65f1951250e3478347193d22a61a38d2e90ff1a3c79f43c3874a0f0a087c10f09711c4602b86911c890f0e225810f118d008e07686910d1e197c388802307fa195430483c304fa33d467d949529790f0e1fe80610d2209641e18cf519f633fc1ec8403089233dc27a85e923f633f4675829f192e00d40d4897a878719ec137861480471c4432f80ab0d220b341698259004633ec6a2914b04de01741e18ca9128622a49a240238e2202ac43f91970046328c0cc8d751979008e348805d041e008c137894307c2112405582d304b20f0c6ba9345191e00e403e87330ff647040ca8c94a383384c25c8cab08fe06ec092519799ea325c0cc8cb11e3f016c09f487f8e221a4413e8cf500ae21fc722c3af294521fe388827d19ea015c169887f015633e4722807d007204fc6584e4589021a4439987fb0972112469fc42107b11c463888ce184e619ec32a861490ff1a3c43f473980a604fa388c2d30cbe00f41e080ab0daa11f43888ca9192e101413783c3128601f439987fb1c2632ac39c84a7118e329c2238537192a06546ba8c8e918f112ca2247398cf61852388c0ab0d221a3c16982590e220ff4202860919f609bc9ed4711807a1a3c3888cfb23e21ce4890807d10ff058c79f4711807a0f0c03e872b03321cdc6ba91f119850f0e0b1816b229a545a0a8d4af2a2d049634886d705aa46ac8d7809726a102ae34782d3024a02ac0be83468157543400d8021004e0b540a891ab078603c40728d33193e12fc05543c3824a04ec0928113199e54343488da919e205440108027235605a4083802f00360b34a8c8d3307860f7c69791c10e210546092815102c604ea0a8c1250226333c08a8ce10d2236a4678950d005a0b340a881c11a6a21fc4638d2e90ff03b4017801b0d2221fc1ef840d098a34c4a7c8d32918f54340928113022a33840768ccf020e465c388d40d0453197c6994151999e19e433f832d1a5a08bc682823b03b63912092c021004e00b433c867f0d1e19f416a82cd05a605441a395170e22231c0928ccf045203840dc832d1a5a08bc4e982fb1a0908a633f867d118e0494388950d05a61a3c0a883470d2236a4678865f1a6603c4083802f003600b41668228918f1a3c1698151068e545c08d819519c11c46a8682d302a205aca8b41518cbe0b3401687110cfe19f40a88125037219e4169868f2a1a01c40c0833f066608c40dd86d50d9e167c2f48bcb059a00b4388867f0cfa054409281b90cf20b4c347950d00e2060419f83330bfe08c2388c153020e1a446d4950d059a008401391ab2a3203b423f8163005e006c3888cfb1962332401c88c707fa01f439487330e961fec75784b919fa112424f83e119f2112c67a48c788fe1a4433c867d07be33d4202940d0e661fec25c844b19f2127c24e850c8e2319fc33e812505a6041c348950d059a008401391ab01da058c017801b005a1c44114c3c307be11fc348868f0572195430488c704521ca4a349177281a100c68585e91a8108a634786910c12173c23f874b0fc208a469f83f90b9e19ec33c909b05ea052405e81b3036218c485e94b308063c7aa59c6910d1e302c0ff8a7e9a7f173c6a48d151f9e17a46a84229a1ce1d2c11d927f0452444c78682f51a7e4bdc68d48c78b9e336c66894b3281a17a43948ccb21ce08ec88943c3aa1a00ec23f8107005e006c0168691059a0ae412c83fd082a01f4394872b0e661d2c87387fb097211241f086550bfe08c41e18cdb19a6332c2e994b287870f0c6858eaf0896344c24f8d0e87871dbc01d80610476076c101951b1a820f2c1e188c70e29546e757805f1a923574225849f1aad1c46a86803b020e0b340108027235654640768163005e006c0168cd72a361ca43a5951d082a35347578d59093e17fc6a98231012a0e9c3888d10aa3b11fc03086910d1e0f7c6a286550c12356c2e78fcf1a9a127425185e91aa6356468881b3053e4c72a8dd50d005e006c348868f28d245dc1fe8d1107be18242f48d4508023532a8cc021004e19e433e8859237a054c28655178d1e0d1c65b5515826a26daa86c01b05aa442ca86551383fe2a8aa87c517010d543616982d52a1e5432a88c68f067e31faa87c01b2a1605f463f550d8caa31bc33d819918da09cc30a550ba1ca5412a84ccbf191e32c46618cc109060104075844d0146453e8a784b8aa0f4ccc9978288aa0b1a3c1a38c7e928700c400f8942a92b015ca4a5503875e0f7aa80c16302760d1c0b58cb6a9ff0a6c31754fda1b23994a7dc01107d553e62428e4a939b27344e754f7a9f253da961c4d725861492585c35b06ba2c2aa7cc1cf039a29b2a7bc9bb29eb074c4d854f38b164f4407054f182fe448aa77c121031929561ae8a54a9db) (ReplayFast.packedGroup 6 0xf401991a51c6d545e0d895119c660c64713550da9f25432a87c1a52381543607a806709020254a848e3128be31c4888950b835206948e08e3eaa1310b4a80d4e91c6553fe32a8e40a8bf0a341478291052a38bc716945f1c8153e61ff8e3700a20ff4a6bd0d10111534e148848300ce03dc06684a7094238fc71d809503524444887942d07fe38dc86880aca97b38c411f80f7052a4ccc16294b384b638baa51c38f1c65470e8e180cd083200c42f483fa9f57123c7d58e3ea92b01a48d391af1c5a356c717546f81e201faa36c0f70979479612d91e49077452c71681e101ee20ec887883d0922019c3c985cf26664c9c71782b1265238d40d88e270466511618c8e328f27100c1afc49107e10b1e147809325fe096c3c491090f861e4c8b194ff06be0b1a80dd01b010d510e6da8e2a927f0a6c49f43bb8c1e390471f849305460b6413783bb1c5638b40ed829f0c5a20ec3ba9113045a08ec17a8d5f1c6650ae0bf833c87774ccc32f8e3d0bd20eea9a8d44b11ab0c4c71943bb85464ccc3198e41090e173c16c82710776323c71c865d0db614c446a80dd088e11242338e3707460ffc1f687d9221e20f43fb862d016a12e246ad3330d0638e403386331c82121c2e7806d26a2235471a8e290542024431687c328e54d468d792bf29023dea789c0931e254d1617a91f19c5e472697b8e28a38313e47135197847208f47158d5f22ef452c82c8e3ca29742446af90f199c238ca868c17f1c65424607b829f047a400620187129f5712242418e3b1c7a027487841d985220194109904903b2077c12c90871c5d3e9e7138fa38a0e38fa0f3c0010016079a79fc1a5034638a4a158e269e3337947194ec3847e38aa722c1771c6537960d18e2902ee4f1a6adcde50832356c71c4de581fe378669f808a9ab74a0471b80ff01260a7c03285d309220e8c7198de502e638d404583fd08560fb4a698e3c9a7f05cc7194cfd8ba60e8c24883f299d34b5ca0a4ce182fe4492661c40f1205330692587c9241d31ee37f80e1256647247bd46e78dc61a543734ae18c3e2b825ebcc491caa31a2570c61d15c12e5ea368ec296b32d1c5eb8359172d2c6663d8b1906c62d6263dc35d06b62c324f4c4fb09e21a32282c5010a0a42fa4edc9cd13d227da4e6c9cd13b525ee9c09000928740dc5a348a98a2e0d1a3a2c135177d09f609a8a1884e7142c3464203a7364b7a0b3c12d026a271a0a8c6ff290502ae0558fa305263e9a055c28f05323eaa041c0f12122231a011c02301560b4c04182f52a22080c169868f01060bd419f8cb719c252ba092c74f1d69020e01182d304b20544036865f01061d14a829511191231cc0b180f5034a22a40c08c6f062606640848863190231b43a6827304fa442463d8c7703ba059c125847f090a31d409281bb191522a60a880ab0dae22a42f487392a0d22a633c867f01060b4c01187452a2254140be832d01561ce40a882d300461d14a8886d72a0e197c03685ff12f60704a4081248e8b02ac10181510e8a0b4c45480830dae250ca259147199e33c465b82891a320764031810910c601144b080930e9a105c21187151a620e8c697494382a21d1416988a90106197c0368023015619e433f82d5059a09641968943003a012c02882310bd212b41149317085a25ec0e08125093e51bc65e83ff2a1125ee36a86cf0d1e19f42cf8bca9287543ca854745809e05ba041c02305aa0b4c041894282df1a443a2415180460b4c0a88c79115234120a8c16f02a225ea656c17718fd324e2fb860892f70b4c0118943aa0a0564a88415182de0b541698083810605d445491f502a122a634788a884533cfc652416f82de008c34782d304520d1c4a18c6d033205f4637494385a61a3c0b78229115305fc1a34847803e0fea256c4ad195108a601180ab0cf219fc169832f2a22327c0cc8cb7040705eca21416f82de008c33c867f05a60cbc101951082df08a4139865502de197c011868f05a60d1c4a188a9108d250e0b18c7318f6322404980f5090e39fa454c04b1bc1211e0b1816f0d2219ec33c868f0bee18240be842d18e631ec6448c6f034a024c07a8487021243da114c65500463234101c42d12c105be14b829f1a35059e04994d680473384011803b05a6059c10180f1108e01f4394874b0452327c4a1868f067e05bc17a8c8f02ee218c649416f8d1e0cfc17a894302de32b46494229840603c40b380230076211c03e872b0e6e09649a291f1089222a4169884702ce0964114820301e2008c01d807d0e561cdc8f887290e9602ac347833f05ea06644bd813f02de016c6688cad834a05324bdc84702ce096410180f1268a11342248023007601f4395873723e21ca487386d703e60a243488cbd19820f643078cc7081e17fc65f9507196608ec78c48a98d2234fc697484785a61a3ca80422982760664a8b42038d1e0b4c1018163068e08a2101c1670dae008c0f9828901560964101813f00b625ec072934528aa1ca442393170cbe065c674484781ca023c030865f1a7a33f40d3819719d2183c7048d5b1ab20a843b7c4931045080e101865f1985080e32f81991951059e36b802303e60a2405586d50d221a3c12c83fd0cbe195430485cf02ce32a46ad82031a2201b42f481e91a9a10046a283d908f24f0402d84ad8332330a101c0e507fa)) (q (ReplayFast.packedGroup 6 0x10749818e3928fa38a404880cf1c5a01940d09351238951f6249848b1c823ae471d5351819e38b41489528a6071dbc71a81b91c5202440e08e3f037a389c32c80cf1c5a06842478f232a5110761fe841d1c6e00f46c48eae8edf1dbca944eb9876a240a3b7ceb91c4e03b40db8e29012206fc71f80cf1c5a08f40678e2d053a01940d086531c1e39043b787909d733ae4a52910b8ca6390275cc0cf1c5a3ae411e95289d73033c71681a11d7203bca9450d3a1a602023ebc4fd1c4d19660de85f182d2389a20fc29505910c86077945682b706f40dc95611c4d033e20f80cf1abe511488540cf883e036c64780cf294a39047198319046a17c4a3e40cf819e107c0768061037e38fc0de8e3526a2068406d807b0e6244843cc815b045e512c0f08e2f1c5635eca8e8e310926121472086591c79056ea22841e819f107c06d80d5019e323c01d803d1c5638dc0f08231045e1abc190815b2605107eaab80c90fae107a8e1c8d51c69107e88595671c82389c06480db238638e420f85cf2ad1470e06d91c30bd208c2ab3d57901920074aab90d121c9555eaab8e26aac738bc7158e31050a096c51955579abe4d4407681692aae3904abc81e103d238ac717803b00f61ca4398874b0f32558cabb8e34aac70684abd55579abe05a4aa195570076558c715555782d24d44aab80ed0342559c03d80092661559ea52806126a20684076955721d643b471482a1037238d2885c0db045e032488553518192036cab38e272ad64d44abf822f003a34fe69f90e4aaff559ca88556baace389c06480db02c655ac6af90e5003a5114117557580e638c2ab5d5671c4e036ca528e411c6655d418c8db4aacf55acab38d5f02d24d42ab5c0c901b608bc00e81e12ad6058c8728d5f294a55d4720556b81b608d42f480db046a178cab5557ba23e06e4983556b9c72036c117801d01924d44043944b1c5e024c0d08e4109220a6c1fe956aaacf55ec2e780c90bc617a47208e39083e1f5e0b19228883f124406490551c6e0bd43eb8e3d0856107c71a95672afb03cca9447d789220e8c07a83ff2ace0fb471a87d7037207048359307285238faabdc0c901b655a6118910b803a442aa8dc4911c814d4606d8d5f26a24c9c11a8e2b2a36389c71983132ad14d466af80610342173c2f185e91c8238e424893511c4e06f40db81bf1c6a38a471f82a10dbe02440768746a6a3178c72085e91c7212446af935101b608bc0f08e2b1c6655ec2fe833eaaf7357c719823f1c620e3cab453519c7239042e781a105ea05343aa87db07e20fcc03b800d002243dc150829b26a238d2abcc0db239955de6bd9546aaeb38ac11f9546aae71d543ed83f0aae320543eb54a581b6323c0b48e271c6652947168319046a08bc2f384f3217d5296aa181691c4e13f471c80ed034201840de8e35054206dc714809122221dd488795711c3e0fcc03c94a4aae3174cab7c4fd1c7155b6a938e30aaaf0bd4a258e2f0536024c06d822f03c238ac00e823503420324aab808723860ff471c84912ad753f407a842b1c79555e6af90ef0922555aab4cd5f01da38d40d080db00c255a417a8db5289608d47158e2f0bd2178c11f8e391c8238c4248951d224251a42019526aad3357c0768e3501b6323cab18e2b047e38c432a8e410542559c71c85e904624ccc7178505012638fc2498e7eaacf068415084911cca39fc0499565801a38bc1f985cf2665558e6af80ed01b607847c793271c72173c2f18e4109223f3c9828e36aac345f4714555fa8ae38aaaaed44b012638baaadc6591c61556617a822eaaaf17a471c4def853639041478e310bc637ba9a8d3511c5d555614982a11c623904081849b234d554e2e79190aaa3512c717554f854a4cbc11a951b1c55553624083a50869552e00e82308e370a44aa3441f856204040d2841f010e38dc00e83a30462173c38d814caa93194c71e5231a4620532aa3c6551c6118c6720848701ee173c14684fd1c4e018c0d891e51c5a0aac7179329107a18c436f953ea3cb06c403182fb114a444438c8775001e08b2452c0090016229283ac0f7051a0ac41568e2d1c5e452c8cb8e2b1e1a41d48f251a98126077c0e891a91c5608f48e58d5e93230a3415282a71c5a38d40ef82fb045a1d444c855459c82550e24884932a8338e4a9fc4f51c7d54f6142825b047e28daa9dc38922720e7417a831923ee389c714816921ee041c0c65537834a069c71383231c6954d6147825b05893e8e0818e3d090612147d18e389bdf03fc6af81031c7a038c0658def1c5a54dca9a8230aa73434c8b7553781c603fc6af81031c7a37bc71680cb2a7238e4a9b8230aa7303fc6af81031c7a038c725553781c603fc6af81031c7a37bc71681ed83d607b464789e8aa6b323c24184851c72141471f4def812605a40d2829704763c048778eb905ea12142438e331c6a38fc720838f1bdd54ce0b181692a63058471351c7851e096c8e3945aa0a71214829552f882638f2a96c00f044d54ae11c95298cbe38c2a80d5011c61549e32f8e3ca5fb10642f492fd07f5549600c809d018a38ec043842b1c7a1064a868e38aa4701a407f80e0aa43069c1498822aa3f0634714551d81260a6488851b385220a5c71891b31c5d546e11d8e33063238b2981d1a5260554660368c8f28ae01ec715803503c2) (q (ReplayFast.packedGroup 6 0x38e21d5c02f023a047c0a9811b1c5206b404880b50bea38b403282f7238a009c01080bb08fe038417e8e3f0f2e38f48de81011c6245c46af43a98dda1a3217ecc8f090a123c71c85eb2a5e3e6a17bc021004e02ec07180f501c2126c71e4153823638a42fa8e2d0042009c05d8e4102a6038c07a80e11c7a125c24c84951c7238fc71d8523264655c443641539c82046c71481ad0bea38b40328091016a32448d9907b22724444867910f02a613f471c85d319fa387c1f98e3707fa004c1d583a9042608b417e82f727fe38cc33b8d5f109601e435a86bf145946ce356811f023a323c2d6868ca0f7047408d8493092238fc83d8e388beb51148d945ed8bda17d434651c3991e1ab4a2c51b3805a08ba05ac0b5051a00b411780b52366390415091c2a36f100ca7c8d5ea36702d4146802d239902d671682911c6202ec013828d016a0a7471a802101c20a5c717829f1c8200b464790870c1a0b449c8837a816b008471691b31c7a0a5c71782911c620a7471a829f1c8202d414681070176323c2538e3f2a8e0e141c082f505d20e1c1c7860d0b1e4eb419391b71c4d551e14f86491c8146ce14f8e410176126c8d955398de61a04309552b836a379418a8e34aa1f06a48294859890e12442468e3d1c7238ec04e8858aa031b740d282f501c6031471882b3017601c40b481051c660c4c71a955507120dac3de85e322424c9caaf5307820e063498354e98362448403180f52a3a38bc394800910460a74a52ce2d0bc64ccaa10c1b102d24704a9c927f81ea323c03e84031c721cec4f451c18362018c07a8001000e000c01d81491c561d543a7932f0fb6173c4248e390be639048adc48705424442896c1a71c6943c611e94209f9f120c07a8fcf02d24702869c4b7089239968288d898a4215b21dbc0f500ca10b48328e37076e0ffc71f88c120a518fe15a8069017603fc1c79525070618fc070498b9c5a076c71c805f0ef61dd486787db09220a7c2e9806519fa0fcc71b800d00a2262c71f876f1c7a03d4a879138931706a488880e3010d259e3ed8cfc8e870aa4896471b8352100c07a849100ce0a6c04991c510461d2483587290fb61c6c3a185d31c5a4cbc6d68e2b05ea00ec03f954f1c4e53eca14474381260a6c248806701ea1d0a38dc06701ea1d243ed95528cb30a6c12643b7aa1a38ec24f809d01760edc71880ff234e195471685d31c810ede2e783b721e238ac11c8e331c5a05fc04580890196552a1dbd50f076e517c2e7950d1c76120c07a80670cb238bc3078e410ba64ccc71646598126096c824441d9cca0faa1dbd0f11c55056e2f48e2c819f433c4b740bb8cb21c6c6af815b07fa107471e80f522b638e40678e2d034203740648485076e058c4b380851c56007c1fd85cf01760744aba43b78e36357c0ad83fd01920edc6f08e26876f107471e848502b60ff407a915b1c72033c716898b037238d414e82fb076e173c1f18e3b012a39fa4c5c71b1abe056c1fe80cf1c5a262c1489500931738a420e8e3d090a03d4a05471b82b60ff420e8e3d01ea456c71c80cf1c5a03742028e3724ba13d42e785e109fa38fc7208e2728fa529414f91e5281638d40dc8e2882b7107471e815b090a196671f915b044713d471c415b883a38f407a81a102b6088c6af86591c6a06f40dc81c11c4e4c1c71f871b223e1d543fd8e128e3702ec20e8e3d01ea456c71c80cf1c5a06840648163289a105c4b394e91c5607447184659883a38f407a815b0176033c716806503420a741db8e27037e414c71f43b7819e38b420e8e3d036f03d414e91e48177107471e80f5019e38b404880bb1c5206dc0dc8e2723ca38d2111c41d1c7a03d40678e2d0446024400080091c5206dc0dc8e271c6a05a46c4927e8447033c71682231c821c6c1118e41083a38f407a815b019e38b40d091ad047a551a111c41d1c7a03d48ad8e39019e38b403281a1294a0a7c888912100fa000c86c87d6843753fc718415b8b9e456c71c815b1abe10648ad8e39083a38f40678e2d01ba03241fd83e3003e0eb41db8e3b08ee021404a930f02c6055c713898b1c6a06e40e08e290a8638fc2918be082b7173c8ad8e39083a38f40678e2d00ca068406e815b2a560fec1f183ad1c760254987873e82b7033c716829d0446086c71a865921a6056aab0d25d1c6d54ae8ad94e7882a38e29a8c03d1c6d456e0678e2d22b6389c0de8e35053a06840db8e290122107471e80f5037e38fc03293511abe100c8295351a2b6389ca73817526a153c61ff9238a9cf107471e915b1c4e06dc71480910342033c716806501ea06f471a829d037e38fc1fe9052a6a30324045515b883a38f424180f51c96357c064842d29ce38ca20ec0cf1c5a197c718829101e610746af842b0192456c0b1808aa2b710746af842b019e38b48ad8e3f28fa53c404880091c5206dc0dc8e271c6a4d4417d952aa2b7456c0df8e26a2b706ec71481c11c6a033c71682fb22b654ae3a8952aa8fb123ca3e8e38aa5738d40678e2d083a357c82c8e2b2a563592a78c41d1abe10ac0678e2d00ca06848e2906b2ac253c4713556181923782aabc173011553c60678e2d26a24c1c0dc898b1c694d460d0911e8edf53c4719441d8ede38d40de81b91c4e4c1c20e9303a0d6052a20ec76f1c6a070471f8659037a389c0dc930701da) (ReplayFast.packedGroup 6 0x38e2125c0851c7212440a98e2d0ba6047471381ab012202d408382f50e32056e0428e39023a389c0838021004e02ec07180f501c238f424c84951c7e219c71d4153805a056c0a980f30dd638c20a9c18302b6054c016824b03b1054e0428e39023a00b42488e410566054c11b43a591aa08ba0adc3a50bbe178c0ad80851c723904193c49103b3047471380910356041c05a871882b70bd4a258614810b047471381a5023a389c19385091c5a38cc17d8e3509be357c0ad80850b9e0bd405a80bb0a16076471885eb871e0dea0ecc0b501e6056c04285cf09be357c11e8f131c5e0474713832705f638d417a81d90bd602441c391c88bd703cc0ec82c900163b343ca450b854e0ab47188e2f01e608f478945098bd2021226fc08507ee006ca6b415b89be056c71a44df810a0c9c08e8e2705f638b42f9954482b7056c6af847f0042009c05d84df01c20ad4aa244df820213d471e84851c7d056e08e8e2709be05a40ad44df810a17a42f08e2d1c8208f4243956c82b702dc05f80850b9e047471380b5020e447c8358ea302b510de71a93091c5d0fa608e8e270042009c05d923d020638d48d382fb1c5902160178085082a0fea042c11d1c4e02d4083801b019a11fc251849d092e38fc71d8e3d0366025407a90d902c6105404281691abd0c9e08e8e27016a041c193847f0946127424b8e3f1c7638f40d9809501ea1c62193c01b082a0fa471e83271e86357a193c3271c6200bc20a84df07f60474713810709ea38fc0d9814f20d605a407985cf023a389c05a8c8f28ce38b42f685f302423904714849328150c9e1f48e3d0042009c05d832702061d0caa243e9aa7e03d4017841507f6173c26f811d1c4e02d40838c8f0366121438c8091114a38a471681210bd90c9e08e8e2700c602d4083802f064e0a9415382a31c5a38d471781b10126447488880f51c7a104c1fd85cf12d60eae3a8896e864f047471380b5020e00bc01080270176323c070952301c6357c0b481a5029243dc835809100021cbc714807d0242048c21b4273816a041c016871904970bd4119415385d23b9208fc75d073a1e1c3ac877503be0bec1258225057a47da08ec0b5020e323c08d811d023e38a40488153064e0eac72082a9056a0abc1598e311c6a38bc71680f3069201941f48e390a0e38fc1398e3b1332122c3ab43e982a60eac72082b31c5a0abc71781df016a006c06582a91c6217d4032811b1c520ad471a834901e604741938091023e041c0168c8f2ac60fa40c4875d0eb61e1c8e2824b091e096471f820d0a1248ba1f4c01b02a6032c1d58e41056638b41548e310bea0abc717850b1c66077c05a82270cee357c03280f3064e046c71480910a4217ac39591630912120c1f48e3b1c7a43c482693508bd7054c1d58e41056a046c1578e291c6a38bc1a482b30bd519de0b990e48beb08f469f8d5e8a17054c1d58e41056638b408d8e29056a38d41578e2f0692077c05a850b0ee50eae2fa8153075638c41528e2d00ca046c71482a31c5e0c9c04880b520f6458c6ad80ed1abd17d608d8e2902a60eac71882a71c6a0a8c7178349054a17ae71681df016a142e884824e87570eac7168e33023a047c0168319238608ca1d5c1530196006c1d5823d232e357c42d8e38875703cc193815301be046c7148091016a00bc27c8e3f09260eac6af84391c72142c2e7841907f5142e03280f322721e647898e2f055a383c71a443981e6174c0e891771c550eae1938065023638a404880b52222443c89c90cf075638e42e9805fa6ba017a1d5c327023638a404880b502a6037c08f811d005e323c1d5843787fa419a1d5d1ad2316173c01e9560864f046c17ece29035e06b627c8e3e82a755bc0a98e41035a009c01080bb05fa038407185f51c5a046c7148091016a174c24881a3253e4d820a9c0bb02a638d4193815d07090c9e013802101760bf407080e302a638d42fa8e2d00ca046c7148091023e047405a8c8f0dba1bbc378868d1c7e06bc3058e3b0916148c8e288150ae106b617e811f023a00bc64781ad1c72105483341ad82a638d42fa8e2d035a10dc72041ad8236047408f82fd004e008405d80e1191e17d471683ab01c6054c71a80651c52024405a83270d1a10e43788e3f035e1d243f481ad0c1638ea21cc0bb070a0c5471943278dde0c9c1c24437a32e38cc9248e3085fb0bf41d2c0f52afa38f217ec1531c6a0bf471983151bc90bf623f85f51c5a019408d8e29012202d489c8749107a1fa417e8e41074a127421b43a5823638a404880b508fe17d471680650e921fa417e8e3b1c8211fc04880b500ca1d243f49139107a4b341d285231c7e128c21bce390ba618b21d2c47f005e006c21c8437074e0e942248e391c6e103c1ee42fd88fe129425384a11c7238fc71d81ad8a4640fa0a9c153035a0bdc08d8e290bea38b408e811f0756019464785090d1a18342f541ad82a60bdc08d8e29012202d40d685f51c5a019408e811f07561d243f482fd0eb6041c6478e3f0cee38ec2918999069238bc306868d08720e9c2858e388cef38a4032860f0bd71e0c71743ab991e0eac71f848f091638e471d82738c1609ca1d5cc8f0a0e38e41d584891c750eae30585090d190bf60a982f7023638a40d685f51c5a0194048811f023a02d401791c505fa38fc1d584830a0e)))) (q (q (ReplayFast.packedGroup 6 0x13fc9ce411da62e38a2067c2b30bc6243a05ac3ad198502ce15283a4810b17a40f6823080bf357c042805f2ab5021601480bb01660aa48de4029804e00a400c802b013a38ec2448e390bc2104c7db405f80be02ec03680851c5902ce6af8e3100be11fc05d80e1016638b405a8e35023a540495182f50712357c02f80bf08fe02ec647858b019e38a48b78753073a47dc717860d11fe054e1878e32823b38d41c48d5f00be05a405b80c11b6a38ac2f1945b206652ca067cc8f019d02d66af80b3016a38b2067c88d1c76122471c85f30a0a08c205ac0bb0de2017c46a83848167017c05d808590a2362c17a92151c69017e15982b51c5a362c71a4027991e021471c805f1c52048409180270922123c24484831c8238fc71d8e3d0c161a3437685971119009e02f8e29023a389c05a81070042009c05d81531c7e02cc0678e410312129c070815b1c7a47540808e311abe05a4483415b8166033c720818902a638fc0ad80851c72047471380b5020e006c0d28e4b21b241dc6af40cf82a638fc059815b00be38a40428e39023a389c05a81070036008401380bb019e38c48ea8e3d034a392c6af952301fe127c8728e3b02c6025486c4221907a18b2067c0851c72088471685d302a638fc059815b023a389c05a9197034a047a059c2211c5a021471c811d1c4e02d413980b305ee39042e991e51c6a0a9c1568e311c5e465c83a8f0d1c7a1dec3ed932319fa38ec8268e368167037c1108e2d02a638fc0428e39023a389c08380b301ea03cc71e8e3107d20aa4151814f1c8238bc3a985d3019d0bde1108e2d023a389c05a8107056a0abc71a8e2f03620bec3ea4273844238b40a98e3f00be38a408e8e27016a041c29b8e3b012a09cc17b8e41056a38d40d8919c85ef017c71481531c7e14dc71d8521044238b40428e390ba64c92139c0df02a638fc08e8e27020e02cc07a80f31c7a38c41f4814f0e9a1f8c13942218442017c71481230242470a139c05f1c52021471c85210a6e382c71d422184420a9471880f3023a389c1588e3503620aac717809304e5088602f8e29024600bc00d8021004e00b4647822f0462177c9ca415b8042009c05d80e301ea038424c8e3c82a700b40a98e2d04420ac4aac815a84974bdc89887031201056e0a98e2d04420ac408e8e270366021471c805f1c52048c09080b5020e00b464794290eaa1f6c0ad8719012602540068e2f1c760fcc2e782370c220c94346415b805a056a110c1531c5a00b4110824b01e638c4152815b82b6173c118424b9c6a092c0428e39020e0474713822128521d543ed874f02a638b40d9805f1c52048403180b5005a1c64a8e800d1c5e0fcc15585cf25be08da125c0851c72041c08e8e27044250a43aa87db0e9e054c71681b300c602d412587192a3a5592125c05f1c52048c64780f31c620a94a3285cf02b508860a98e2d05ea0474042856300be38a4091802d1b0a08ca0a9c11d1c4e054c17d82f71c69054e0a98e31010a38e41108e410ba6092c08e8e27036602d4083815b114a1c6217bc1531c62021471c82211c82174c125856300be38a408e8e27016a041c00d8021004e02ec17a8e33071e4bdc1c18e2f1f9a024c17b80e301ea03b40708e3d1abe130404342f783660d1486c424b823a389c08382a3054e38bc71a82fb075650a2110c18902a638c415482f7023a389c0d980b5020e436438c8169289a0bd417d8d5f0c7e38d20a9c11d1c4e06cc05a8107003603cc0a98d5f044239040c4907721b10886079811d1c4e06cc0428e39016a07662e99197023d054e079811d1c4e06cc0428e39016a08f408f85d31c82054c0c4c093012a38bc3078e3a82a7047471380b50366041c0b490d8823f4a7c5e983f280bf047c02f8e41023a389c04880851c7202d4010802701760aa417b815301c2548c0818d5f1c7a05a4241888482a7017c720811d1c4e06ac04880851c72018c05a847f0942126c3a48e3b1c7a1f6c0a9411f80be390408e8e27035602440428e3900c602d471880f303b21d243ed811f0942126c71d8e3d02a70e9c8db83ea823f38c4079811d1c4e06ac05a809100c607643a4881702a638b40c48e3305f638d417a811f00be390405d92151c7e0e1408e8e2700be39040d5802f0176323c36e86e90ae215bc29085231c76111c1bd838d0db6163c2318e3c83b3047471381531c5a062417d8e3505ea38c408f805f1c82021471c80bb091e485471f41899c62047c0a98e2d010a38e408e8e27031238d40ec8fab10a2357a0ecce3101e607620c4c11f01e6054c716811d1c4e21a40428e39023a389c0108027017611fc24180e11c7a04046c58d5e823f03cc02f8e4102a638b408e8e270356021471c80b5020e02ec15a82af1c6a38bc17d8349023e07640c4848f0906148471f8e3d0c96165c895405f82a638b408e8e27035602440428e39016a174c248805f044238c40798439064e357c17d850b1c69088602f80851c72054c71685d3023a389c15189911c5d017e0428e3902a638b42e9811d1c4e02ec125805f01e6056c71882fb1c6a17ac719405f810a38e424881531c5a174c08e8e270356024403180b522721d2486787db044238c48cb805e8443047471381531c5a0c9c71982fb1c6a021471c8491035602d40488063227220f412585d301760882193c085064e) (q (ReplayFast.packedGroup 6 0x33c037839d02e6357c03080bb1c5e024c14b8f0d0eea433c151827b01c211fc25191391c7e0e4ea9589851c4d09ee04e827b11ad0a8e717809301ea05cc6af806105520a9c7208e35225a456a13dc5dd0bc2186a0a9d5291c7a38c4067806f02e6357c05d91af1ac2127471b8e3b010700f42028082819f197c0a98e39073a05cc6af80bb1c7a03d4201848304f638ec8ca910f0fee033c717809b234e38b432a84b91c824c3c14f84191ac208ec71540cf9c720e740b98d5f1c7a09ec71d91950fb2433c1c980cf1c5a0a5c4b782a30e3e0eee17a8f191c4d033e123827b02a602ec0674393848e09ec71d8e391c7a054c05d83931c5a033e39d80cf0c350e4e1ce81731abe46543e9910903be0a5c38f86551c8244b432c82a722d90a8e24181731abe03d40308e33071e38d489682fb2a3a1dd44b7427b82a602ec04e91a71c5a38f471c81731abe1954720829f083208ec715827b05a6368c844427b82e6357c32a8e411c7a0a7c20c823b1c561974647827305461b6c13d942504150a8e0b98d5f053e106411d8e2b04e638bc38d8e3f073a51847e78e3684e70a8c9b241539c720e740b98d5f191e11fc1c986d904e60fb432a865f1c8238f421c8e2d0e76541c1f485e70bfe17e424d8e3b093e38fc38d8e2f0776054c346449b82e6357c20180f5232a443c3fb88c7097238dc22483d88873096423f81731abe0a7c20c823b1c5609bc71781df127d10660b98d5f01ea40021f6c2d304e50fa6a2590c3051109ce1ce86551c8205cc6af865f1c7a100c07a93c908fe018401380bb07da38b41f48e2b1c660e3c71a8273034e512ca998e2f28d24484a8e43ed82e6357c201847f053e38cc1c78e35034e1c7c71d849f1c7e384c36f91990ff10fa68c0932e8727323c1f4839327910fa612c839d08fe323c32a8e410cba1b6c138827b1c5e38ac0ee893e87270e4c71943ab880651ba1ced52707561954720839d1c5a174c71c85cf082a0f8c71d848d012a01bc14f81731abe018401380bb01ea0fa415191af05b2128c1378e3f1c5608ec0ed803b035244448768775044a0bd4a9943e981ea0eac32a8e41073a38b42e98e390b9e10541f18e3b091a025414f81731abe38bc0ef83c31c6e0eb492e92db279238fc12c86590f0e26143eb43c3891a10141e143ab873a38b42e786550cbe0b3c7208e3d053e174c71c841501ea02ec42c81731abe01841d583e3094638ec71f8095294638d436f81b524250ede8c9807e875701bc070802b07f50e76a9385cf266638bc05d86551c820a94487838d1c7205cc6af873b0e3638fc24f8618871b0a94042424b82c60582119d0bf046107b614a911082e707b472081731c721064481801f29ad05ce0f68e412a1238c4a2f876f1c7a03d40b98e27034a018c241842d0466058c9ff91251c6e38ac1ff824b2222443c1ce83e91c5a08e41db424b812623047178239294908ce0b98e270ede38f407a95091c62517c2168483034a092c11994fc84975424718945f02e6389c3b78e3d0906069407a842d001a1074119c3ff1c6e43449ff41edaa1238c40f68e390ede38f41d58e2d232e0e320f6c76f1c7a121c31295091c62517c07a81731c4e069420c8e3303da38b41198093012a02447178e3b1c520f8c2e788a523ca38d427a82f5049508cea9f876f1c7a03d424381731c4e018ca848e3128be06943a488171c6610642c78fc3089208cc7328e3a84671dbc71e930f02fe4ffa0f6cc8f0bd24bf46d081ed07724a2c119417382e638f421581011bc105ce0b981a91c7e141c71c950d1e7e38ea0b9c0bb02e638c407f952509360fb421c8e411c7e127ca4a449b9c765434ab7443989fa12140b98e31250238dc21c80f51c720ffc1d187d107d50fb625082a92a4505ce01380bb191e0fb471c8e33083205ccaab8161011203342818311003e419a1f6c3ed1c6e01442128e3302e6022221cc58f03590fb61d183ff0906517c07a8067004e02ec1f5910f22220244a8f43aba1a20eaa1f4c48307fe480a1d5c42d090601cc0458089073a38c4065801d0fb20a54118883d074b173c316438d9c7210b41c68e2d2296262c715438d885a0e343ca910f21a20e76241808b20ca02240658e37003a0ffc1d182310b9e0fb21c6ce491c1e0e1c71a8e33062650aa18dce391c5a0c6c715838d1c8242446af842d13150c6e148806701ea11fc8a58e410942129c71d8e3f012a0e9c8db831a871b0a442508e3b094e38fc8db809501ea11fca698d5f007606a48c543459c82128471d84a71c7e46dc1d3809500ce03d423f81e91c5e0a3c18dc1a921c10c3e07a82b105560acc71a8e2f1c8206c4049915a805338cc1878e310532024c19380ed05ea0c641398e271c7a39fc08182a5017611fc42c91a700523902187c299048e024c193953701da0bd40368061004e02ec15c830f047e38cc715953b03c211fc18d839d00fa0d1471b805d07190e7623f806d004e00d401e8e37071b4f04a198e3b091238e218dc38906350d161fe840128fa550218dc02701761ca43dd91f72a3d0c3e193953705ea38c40798027017623541a28e3306320c6c1878e272a324c1c99843459c6a38bc04c8e29069222ea193c1692a210c966d681031c7a0bde719827385ea0c64189830f1c4e508471a418988260f8c93583b90c25056e0bb816109e6) (ReplayFast.packedGroup 6 0xa47168291000e38e424e8e3b047a128c71f931d0f220b241c382131c5e02ec1118e3504961b7495f424b819e00a4716829101e605cc6af806102a6001c71c849d1c7602543a487c3094a18bc7204223819e00a4716829101e605cc6af8061000e38e424e8e3b047a128c71f931d0f22383a109c1471c7a054c0038e39019e00a4716829102e6357c11e80f300c202ec04981df1e264ca488885cf0f0e20f4890815b1c6e0eb40d78f9b07f6390406f90cb049e18bc1c3835b241a38d20d7c1731abe033c0148e2d047a051c71e912102b638dc003840d1c71056e01e840528dd051e32980071c72125c03781731abe033c0148e2d047a03cc05d821304e64c24717824b0b9e413c71b803d02b61f94890877500f6051c866415b8446001c71c84970496173c1fd83a102b638ec72080bb0426009c706852104f638fc0d7903d1c5109ee2838ee2849739040038e39092e02ec037821304e64c2471780291c5a054c067829102e6357c11e89251e19084e0ad8e3b012a001c71c849702a601bc06780291c5a0a440b98d5f047a03cc05d824b1e26084c21b424b819e00a4716829101e6056c71d809502e6357c0308153000e38e411e85cf209e38dc01e84fd0be243b2109c153019e00a4716829102e6357c11e80f300c2009c05d821321f2001417a82fb21da092c71342739c6a06c40da8fa68447001c163415b800e38e40ad80071c72173c1fb80290176001c71c806f21fa033c15c8e4104460adc71a83b5013a125c0a98e2d052203cc0138c8f20de479471385030a0e07bc37d8033006a088c71a80071c72054c06780f3005238b414891e51c4e141c71f86df036a140c1da849702e6357c11e8061191e419c13988dd21d909ce01380bb02c605841888e328447001c71c849702a601bc06780291c5a03cc05d93091c5e104c1f185cf235213f40ecc4f51c4e06cc71f415b88260f8a0a9c0071c7201bc05d95431c82054c71f8485091638f471d841121fa18f41f141538446001e00381531c4e13e40d48e3e82a70694003414785ea009c05d8163028e54c20a2c5d32215001e06780291c5a0a4407980071c8212440ec4007aa920f9406780291c5a0a440b98d5f047a03cc05d90910636100c2418e41000e38bc04d82af01c201ac713814510f202120a2c1b1028a38d2003c0291c5a05cc6af80cf047a424472083e50636001c71a82b502a60514713925901320bf20a2c2b5017606ac7148099028a03820a9c0291c5a024c24181731abe100c0678291047a03cc042c061242d001e0148e2d03be024c24181731abe100c0678291047a03cc0309217090605cc6af8403019e00a47168291047a0214112877b21ce1ca4878800724e502160d883ba8053033c07981731abe021414682b30556390471781531c7a121c0ad8e3908060aa4715883b074a05cc6af80cf01e602141558e2f056238d40a98e3d02b638e420182a91c5600a46cc415b82b6054c71e80850566390406f80cf01e605cc6af94330bd238dc1f183c31c75056e04282b31c82033c0a98e3d055638bc04982b11c6a0a3406880f302e6357c1fe82a91c56056ca7383fd090e03cc0b98d5f04e6173c6cc82a303c201b40b98d5f004e00d401e80331c6e0f3c107427384e609ea0adc0cf082a38e41a28e3702e6357c0678e3301e602141598e41055638bc1fe82a91c56054c71e848700c20e8c0ad8d990632389c063830e82b705cc6af8061004e02ec64785cf0bbe21240ad910f061e389a0a9c42702a50b1e2098e38855300ec11f807f0e621e64a9a4153810a0aac15981531c7217a493583e30772186a0a9c085055638bc1598e4102a612441588e35019e03cc0b98d5f00c20aa41638e2a868b05cc6af823f1c560aa60f0930482a705cc6af8e370802054c04282ab1c5e033c15c82a91b3254f471542a982e6357c04282ab1c5e0ac40148e348547545c8c54153810a0aac9ed408580da02ec0428e3d21fa38ec15181531c710a8e0428e3d00da02ec24b80e1005617a4209926a82a7021471e806d017610bc0a98e3f093250bc3934153810a38f406786531c8206a414a83a70912025407981731abe0184888910f07e60a5407981731abe018494e8729004e02ec2e793271c56515c1939532810b033c0b98d5f010a38e424181530b9e178c720829504e609ec11f8e2b107618b213dc0f302e6357c1d58035000e00f401d88491c6e38ac3ec85cb03c21e648bf820c84e705cc6af872921c61e4a0a9c0851c72033c15c81731abe02ec9938e2b007608fc1d587310f3252f41188345121d033e71880cf02a60e347164153aa5238f471880cf00de02ec13d8153090e12047208e3b0552027407041539c6253fc718839d02a638bc14b95291c7a03d40b98d5f00c209cc0a98e2f03be38cc718839d017e44b4153838f0caa0b647208259127d09ee0a98e2f052e05cc6af8e332a5238f407a8e31019e0e74030847f0946129471f8e4104e654ac0d98e2684e7024c490415382e6357c0a98e33047638aca948e3d01ea38c4067806f00c202ec8d782731ac2128c24e84a5071e38dc71f8e3b1c8238d42028095053e069c8294153aa5238f407a8e31019e01bc1ce80bb1c6609ec8d7815308fe128c24e84a51c5638fc71d8e4103b60254889829f219e0e4c109427b9c6654a471e80f51c62))) (q (ReplayFast.packedGroup 6 0x357c0b48003018202f407182a12382390403d872929d2220a005c00b0005002600180091c5a002e148829f0435002600180c1000e03140b98d5f0176002471a82932aaa38c471e82f7001d002600180c10171000e00180cf1c6205cc6af823d001638b2001c00902e6033c0038105005238ec02f8e390026389c6af811d1c5a000c394874b21ce133c1f185cf2a5a052a014c0131c4e05cc246848b0051000e08e8e2d0026389c0b98d5f02d2033c00381051c6202fc004805f1c72038c03d811f000638dc82785cf2606519a08ec0bf000e032ca2180131c4e05cc6af8169019e38c405f800701c6032c05d94570e621e6408e8e2f1af6471c71a411d8e621e6439487e1019e38c405f800900be38e400380e3206641042e78e41083e383c1c38e3526921b74315400b819e38c400481731abe002c76140cf8012001c06580bb10b253fa05fc00905ea02fc71680cf0026389c00381731abe38f408188511c6102fe17a80bf0026389c00380e302e6357c0058e2b019e38f40818e3102d247aca2b40cf80be38e4242953e80bf004c7138173090612442478e3d0053390402f8e3e8017078400380cb04623e3c2f1951b1c71002600580091c5a00a405cc8d50026389c00380e3019605cc6af8235218a38ac11f8e31020617a471e8e4b1c7100a60098e2702e6357c0b480290026389c0d58e290016009c98b40298016002471680290026389c00380e302e6357c03090ed000600ec87b8e2b05ea056a014c02701220472004c0131c4e05cc6af81690012001c07180291c6202e41c3872d0012001c07181731abe01eca858001019d02e6004800b0026389c05c81a5019f00a471880131c4e05cc7918d5e8173004c713800701c605cc6af8093012202e47178e290e2e4352014c0090016004c713800701c605cc6af81a521aa38cc17a838f0052024c04891f08053004c7138007034a038c0b98d5f00c23c82004c00b0026389c00380e302e6357c030823d047638c47158e3302060e3c71e8169034a002441187290052000c86c40098026389c0d281731abe05a40498091268a0022014c00701c605cc6af940d00fa38dc20185cb00ba47ec71c400b8026389c00380e3019a05cc6af80611c6a06c40058e31020638f40b480cf1c5a0bec78080291c55033e0058e31019e38d4007c1731abe430c715803b000e004c7138169020638f40d880e300c2451ca2581eb1c5e5474890927e8017033c0b98d5f001608fc11e81471c560784716400b800e038c0b98d5f00c2004c7138e350362002c88887750e9e051471682fb0292003c4b54145819e05cc6af8145007638ac0adc1e1000e032c1174145819e004c7138e35036205cc6af8061000e038c0058027017654cc876411f82e6357c01e81448017033c71a80131c4e001c06580930002002c717811f1c56078c0a381450e52439c0a48db51c59052617d8224828f001c06581731abe08f41178e2c828b001c07181731abe009c05d953300f5047e06780131c4e38d40b98d5f047e047c71682fb116d047eaae80cf9c6a033c0488e29004e02ec0c640cf85ea004c71381b1000e038c0b98d5f00c244443a780131c4e05cc6af8027017645f4a8f40298012208c88890f70e521dd4001800f281a01f41168e370806173c92e8e388013001c0818e3d0026389c07181731abe024c0048e2f029235848358e370e5e5032009c00701c605cc6af8061004e02ec00981031c7a033c8718145005254cc1938e331c5a0c5427e8e351c72069c14e84031b2900a60a38e2d023e0514067800701c605cc6af80611c660c5471a81a7053a208c04980291c5d05160038fa3002500a60a38e2d02e6357c0a2823b1c56001c00981031c7a038c6b08e37281a1ccc3fd8028828b05141c381471c5a033c873811f05ea43347178811000e004c0818e3d01c605cc6af93131c563c046b28fa3017a0a7c71a8e4127521bc436e8e3f02a7163c2b74145828e38b406790e7023e0bd48668e2f02b21ac400380130196323c4d882d109e6518a08fc013000e05cc6af81451c5a0c94356811e828b55bc06790e3000e004c0818e3d02e6357c2018e1f29fd047e06790e3000e004c0818e3d019605cc6af8c8f064a173c4d085031c723e8c8c840cf8fe600a60038013020638f40b98d5f09fa13e471c8e3f0806384a009d56f1c62051c716829102e6357c11e80cf0e52438c8738029023e0514113801307dd047e0b98105000d00a606787291c62051c716829102e6357c2018e3d028a13e40148e3e819f38c40a38e2d035a0a440b98d5f047a123c0d4800701c605cc6af8061023e051471e8403019d051e01380bb1c8a51140b040cfa42e00041d54029891e438c00380e302e6357c03083f3001a06a441140078052001c71c81d9000e55ba014c1471c7a054c0038e3900de033c0148e2d052205cc6af823d01e6009c05d82131c5e06bc71b803d080a056c8c581e70e52025400585cf21ce38ec1f18225093a0bd49848e3505f6389c28b8160835f084c717809b028e38f40a980071c7201bc06780291c5a0a440b98d5f01e6018405d83ad035e444404a8e3b093a4c240708e35055e18c40038e39012a38ec24e925c835f084c717809b028e38f40038e3900de033c05d81af04460fec98480e11c6a0abc318422382e6357c03080cf01e6) (q (ReplayFast.packedGroup 6 0x2df23ecc5ed065d1f4e35486f703720b1a3e8cefb02ca3d523ddc1991d1d1d4e5d981d3184d182e14e82991f91115e8198237056650921a4c7530c021d4c3e9834908ae1b2c7b844578dae169c9f481f30fa1114e305853a86931d4c3e985f906a61b4c1a48bbf18962e043aa93e9189e07cc13a869b27ca50921a4c7bb0ea60d245b585a7078a1f921a4c7d30f761d4c2fc86cb0db21b5c369875527d207cc90e8275284a18943298135092a39d43cd87a308a6115c1e290390eca3a1c3968c0f18260d2498a47d38f761d4c22484db06a61b6436983c120fe0f6c70d82fd1e3e50d49e092f10bf201442d3875507c61f4c3ec87e10fcb1b5c09a8507100a1e9417790a105b623fc58747e18ea61b641a987bb0fa603043ecc5a706a64a245df8c4f17021a6c3ec87c500061e6c0cb911b27bd1f661a98bbf17020d6c54a812d142e1f6443787b107d11f661a986d90dc6429c31285630c2a23d41389333067e4d8a3e9c4db211a1aec426884b10aa42cc3d887a710421f4c5a98b8314b62dfc3ec92b5250a4b8458482dd26ad1f662b987d783a62dea3e9c7c50fa60fa454b8c4d132a04b459e8a1911ea15cc3eac1d318890fa616f83e88fa729a45cf8bbd178204b439289ed162623d42b18573073a2ee23e8cf610d762134859913305da2c2416d88fe8f77180c3a94797882a14323c9c4db0b0235dc35486f71e9606e4a7747738eba239a3b7c5730b3d1d4e30e87530a26247436585110a1e1b4c3b78e5516fa1d5489e8bd68edf311c5ca876f18151d4e30e83530da61dcc3aa87530f2604d45dd47938c3a1e3e09a81d3187d1d4e30e86cb17ae0d4c30e8753227a1e1e63081d317a91dce30e83530a3214543c1877303a62e323c1c9f117991dce0e98c3f18021dbe1e280c08ebb13e494292b48eb74234624475996322d623abc18325a11d5631a82e08ea72df48468b948617161c18542fd85fa15023a8c1a522dd1d1e2a492c28e87121c975473b8d824bb2396c55725611c9e24488868e3f112caa6471b890653c20b0c58d02c11c6637f92a68b6303fc80d400f82f6003a12ac5b104a91c5e07294548df70b4c8f646ef866a50e2376c6a929311ba607e94a081b30ffc06c46778aae23ba135c61f04d519a61a993b88cb31ac47b2464d8a924942325ccc51d61078e105820f03c651ea31fc059215518f63418d8e8c6306d436f87468c5f4a5480b462b856208d230dc55107964af2308d255228917d634f94128be318ec6d945858b0a3dea2f5c56510e50eee16983bb2771179e2a6818724f9177e2d192b68ae30d642b4c19528a5142e2d1861d10522382284c70b0abe3f4208ec3530e1a0472283c1351335084602e82108a0b0f641ef805720bd140e047806101ca3aca26fc135178112e60508559208609b2258c093224d129602d83de89474a6c6ba449ba99e49d224ac2df05e111fe1aa81ae865b0cb419782b1046510e67a081691b9110de1588236883f0d8c561441983fe0fda209c581081b136c96543f7906e1b3440c87a5295a16f21f7c0bb0d0e51221f6c86f21661ec43e283e9832a4f5a1e7cbbf0a3227b21e1d48514ad0eee105916b041d0ee681586188767108c1ec43a5a59e50521cec55123750e662418e4a872f0b7c78843938d223aa49e9438d8962159c85d40b98b4e02ec9f488df00aa09dc05c4345a8060544959432b8bc640a2193c64d0de50c9634b911886371c0c1cc42fd831a06440dd853a85f70bec17e8a86861f016c43b83de84bb027c12e843085fb4cb417d83c514f50bee53a932c85ef04d40968a1485a318d46d942c7a40a1bda15bc35906c62eaa154c495088d0a8e1d5848326e10a26030823d052243b213dc8350cd616ea139c70b0db5093e31a824b8d524b52117c5f70c4a0862116d3811699089e610862115e5088e30c828909423a6210dc03104ae0abc445417383fe05cc17942138b6a02ea106c02d003608320f6c04f011107a63c785bc83cf07043d641d983fe3dca0d7c70b0ad106b631c9236835719ac822415b8da211f20a4c16102b61a5c62987ad02c22a640b0869718a606b40d5869902c22cfc0ad837906ee262446681490d26187c30e8aef183e1bfca4c91ab213a31ea0d6c1610d2e314ca4281ab8bf231420b0c15b0292466a0adc6970d2a19a43328c5d02c2316454f81ff05da1e8440c85bf02b617fc5ff4173a66a16fa0b0c6950d2e17e462e414982921a5434b863318b9056e1e48c3c829318ec34b8c530d2e2e249298357187219a433385570d7621343d887ff069a06542744147882a17a41f14145837640f208fd3970c2904761698396819f4b341d986128183155c09a935b09d902fe31294248177110430c40b9815203f484240b38aae154c621405f8d121a041954035890a06d4411402982c604ec456402781e607b2009c9cd13b60d741b189dc801f0134930400b81ea496a004c465015d001e21e92908007002417a800b1c5a004c7138003000e003c8618e2b1bde5542007c1730006003c003400982e6000c0038009001f38c40828295221500260058e2d0006004c7138007001e38d40048e2f1bde38ac0f080b28013003c71a800b1c5a00240098e2702e6357c0b4800701c6009c0f493171c5243ac01a803b1c5609bc104400f800e040c71e800b1c5a00240098e2702e6) (ReplayFast.packedGroup 6 0x3db462147d98d8202cc41a908b09391eae3d58353016e0d2472847ab8f56154c36c84db03de14f42b18e250db207bc8ef87ab0ab211045b847ab816e39420f7c0b7030607bc2b187d90f5639441a985530aae2ee4a668dbb22aa4f7a452c5530aae31123d5c33105fe20a43ec835305fe1eac17f80b70d8a0b7ca4487d48fb30cc41a982ff0c96060c1988353016e216c4528bd10aa60b7c3ec48a586b61b04a0a87b30f72422c366819b0f89216e22f8b90893b1d143e241ef83060cc41a982ff016e07bc28b849d016621e436087d905be216c5c048799736313c1f4c6c507d112760f7851706a6060c17f80b714523944a668793069107be0f784db0db214ec942850d076a12740378183016e239c2ee890310f21aec42687b1114a3944a6692a5048e1852452c33105fe20a417f80b709b61b649fc86c510be454c1c9875b290a154c552487986a61b5c26d906705fe0b6c0c18331016e21e43ec864a90f30cc405947d98d82217488d9063291204b41e793df1701192e63281d317b9028e07380a288a71b5c3ec41ef89b61b64942850d06620d4c17f85210dae114c0d0818b0c96239c2d689e905d607bc9ed464b86fa145c208841702760d044568013200e3bec7aa9009090a163c325422d90f22c3c116941490f3117c421941d17b9117e0e98b5a88a7136c36c853b250a143436b84528663144417f8353016e0cc443c845f06a61f5c5a9445f90f253344528b5116ba2d5c360845f0c0e2d3a452c879114a04d4a668f14914b1b040e98b92910f2ebc1e28ba288bf0f142598f6f0332117a43cc51910f122160ff8bba90f30b7c362948910f204b4441c9ed03a6284243cc2df20c60d242a9886d839a284242dc8151e2917b61a4835b29990cc630385110d46136c36c93f90dae4b2ca2484410ac6160ca77818d06621a3400d85a7246a237c13c80a7035a185a1f4c557026a4d321a4c557299502de1f486070bda15cc2b182ff06920d4c05b875310b642340e98bac90b72ebc5b88e250fa50cb69cb8332816f0fa42f68583016e1ac426d83530dae512442d928529de22a41964757a4ea419a1f4c75707d217b42c180b70dae21b428c885b0c1121ce1e480c090db1b643ab85ed0eba160c2b980b70d62136c28f86d70d7e17f419694ef289121a683893ff10cf448c23e485b89b616b4a2494ef11fd1d5e3ab85ed0db21d742c1857f0ae602dc17f86b10692136c1a987530bfa0d4c36c86d70da61afc2b18331065a1a24173885b29e64e649f1485b81964ea49f547578eae0fa442cc6b30c111d5e2f686d90ac602dc17f834909b60d4c36b85ad272223fc17e82db08821d5c3e986951c4a44dc09a8b6e909342345fa43e98bda1b6405b82ff06920d4c36b860107d2136c22085a727220bf23d5d08d17810fa62b987530eae21242b9856307d2169461886b5109640e46dd81d318510fa62b988ff05b61aec3d5884d03e642cc3d887ff0b9a0bbc1f483c10a0e3072428cb750182306a424d08d16dd1f4e8468c1c8f573d443a94757a11a2eb22f6c5ed016e136c36c92b5250a14ec9708757028e0ca23c9d13b27bd17b63ab80b70db24ad494286b10bda14542fe88e68bdb0d4c45484db0db214ec22092b5250a4b8435883530da6239c31993db0bda09c4a778661068e144c94645ed8dae17b41994779a11a2a423abc0b709b61b6495a928525c214ec36b81b908a753bc20a906887db137c856874485ff136c36c86d70da6160417084530f2502de1a986d90da602dc2c087d31aed02de365835305fe1d5c05b835906b653b409a8e55045a14642888a28816f09641a9834905fe0b7c3ab837d0db21d7429086d307da16349f0927b0ae61444289859f03060d0409d94150fa23d548048efb0f6609f40d2864b0332213c05b8e8f215a1eac2328b2e87db1d5c1a982ff07da1f544248b350ef207346218519142121260e9875687db1d5c1a986cb07da28a428c813503a6395463243ed8eae0d4c17f86d903a60fb23d5c7b10f8e1ee443a87b30f56422c7d692c521023cf4177838b1d620a7c11c903087db0b7c365852110920fb42b181a9256a060ca0e87b30f72422c3d5887505de4b1479e81650926192a424c135039a39544eb851916891de634e83630db242f435a8563109a4ad43d8940e8eaf0d4c17f86cb09b61b643bc87571ee22c4a3bcc77906a6212458d89cf0a22073c58b484986a60bfc42888590a222f749c0884890b31b6442892b503061de41a982ff06fa1d74514835306c61a7442187b910ea1b8c312813b067a1f443fc8ea690a31de409d835305fe0df436c875d0ae60cf451483630fa23bec3fcc13513d91de61a982ff05be14643bc8bdd16361d149c088490ac61fe2424c3530e8a2c6c16f86d9256a060c74f94528ef30d4c17f86d909b61d5c8468b128eaf1a6435a85d5109a212c26f87b120720d8c421875710810bfe36c875d0d960bfc5ae8b0316a61a7409a87790a3239545ad477985ba2774a028b5b0a22073c5ab42ff8d960bfc36587790a321f5c09a8e551077074c5c84829970642345cd4779827620543bc837d1df628a400981d516150bfe1be85110a260d0417f8b09161e205472a42ff82760b7440a8ead1df60bfc1ae91371735205609a812d13c50fb617183ed1be11fe685288408fcb503c9f047e1a832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7487984af04b2028c28c81cd1435028e0518b7b171e04d452f852b0c022e32295c5a302e60f243038b648147028c28c886c8147061c26b81352812071c3cd87a3100e446c3b288032542149c9ef872d09d6122c2278043014615bc4088734895f1b740f78041016e0d4c36c94c5095e2d5c5e18bd1179e061c5dc81350a562f343029409026a135c3cd87a3100e1d9440192a10e5a13ac217809f078211ec443452b8b4629b40ff84950f42206430385bf07922e8a257c0b706a61b740f784af17922f1c5aa8bb7026a14ac5e28a6b0b4607fc24a87a11032181c2df83c9174114ae25780b706a607bc3008bc8895f0d4c0f784af039e0f3a257c353016e07bc25781630a3214ac5ad44af91aa20143d281350f8a12ba46ac135213d22ee31a8fcc90c7180448e41238322063c0c98123005e03741fd850c907f1ec4404834d0cea20fa41dc1bb031d1f5e3d98801213d1ef626b86c525811b761a981ef0bfa1b745ad80b71792061c0208bd10f7a2f74319948f2522091c21792a5213238723dec35303de17f436e8b5b016e2f240c3804123ae1ab436987ad06ae50543db86430de64a442b1842f25551e4e85090a328391b7636e804103de02dc2fe91d70d5a20ec36987c50f36201c88d8771030e074c62a4771a82a4f7c0e9835718ca3154920926c8dbb01040f785fd026a074c6214667885e51d2185c27905021734978861885331aa41d6830b07f507be0f782990f3915a63ef91010ee107be020829903de02dca638e5516f507be0e980b70082531c14c835303dd12be0e789dc87db29545b6436b8c864a4214cc3530f2615a409a8b130d621f5c05b8bb7030e04b44f68931125a22ec36b829909aa199c2d3836b11aa1a341d7939b1d5250fc82892e286d748cc1238e5285330d4c3c9812d026a27b42b48b1302b21ac43eb80b7176e061c0208bb91176531436b86d30b4e4e4446a819111ba207442683ed0dba0a643db880d0a4e158c31a86f28533061c495892f05be50541a883570532235c2c980f5039206641b587bd0f7e1d3c8e28863095e12047218bad08d23cba1f6c6b306a60fb246ec7b110125054293835711af158c2b286f7178123562e681f3271922ee09a83530f2602dc3eb8bbb176e061c53481ff291a211445b8bc08f27074c3eb8041016e1e4c09a818718691e4e09a87d7016e010487988bb06ae1e4c16f85690da630d459a8c450d621bdc2b18a8f0d763c2442681ff0f62202461f83510a522306123842f246522eea0a8f070f6522de1ab824e915304b44ef47d7826a1f5a44bc3c127d115a609a85690faf01041a987d7026a2d4a2b4c13506a60bd42b4836306ae093ca76487986b215a69aa87b10ad12176250844690b7506452d47f9847a0bea3ecc61d08311f4612886168dcb114417945f3848e4f6a2bbc18725921f122b5c6b3067d010628980408a5b04d43a3452b879e2f243a281ca84074fcc158863c81a303449cd8202893b04d45844451826a2e0a1f4c05d0b9647ea1d2d07f1e3d080e35890e904050d06072935e866304b409a8a0e85ff04b43fc427d8bba49720e2c135039501060e280410a2202dc0e6827d08a604d440a8793030e283a13ec27d142e44f44f1427d8aae395450f89e7213e0b7c0c387fd22364f5a0e2c0410a2202dc36981c50aae04d472a827d0d5215dc37b8357039a287c4f3909f030e0e9213ec1cd145d07160e2835724a6073450c41c5839a283c50b89e31432061c2bb94150f66422c42781c50f89072e9ad909e838b42e46ee82f68083144405b835300821b4c0e2908d176e27b45e08b53025a1aa42bb86f705be061c3e28357289d071628886d317922efc2298bdd16b6427c35485770dee061c3fe835729a101061a982590d8201045e48bbf08a62d6c49d89f50a92061c26b927725821ff440281c50396201c88d87670f4a14ac29394150e5a1254245836508a23b22020c6dd0d821a5413e89ef112e27b44ee8549030e135c09a84e925821ff44029039100e446c3b387a50a56149c29694150e5a12542b5836508a201040b6c0e702d909f609683410baa1b2c0f7ce5516a502de1a980b7066209f40f782ff06830d041f4855713da2d4c5df812d22790fa636088352116394424e4341978221e44fb855729b507be28981ee84fb07bc28993e103060bfc1a083e9025a09f43c9881487d30d040f7851305fe02dc9f08183039a3c142ab8a190f26278a1a0c3310db207bc289850f27c24a142b9835305fe02dc26d887906821ac497088e7068e0fa2229c12d29550fa609d928508a653bc06481b9065217cc753808b115a52aa1a0c13b06fa0d049c08efb29564a143e8422d8d8a450a0f7c1ef0d621ab4349833106a602dc3ec82ff07d21b0417f86d90aa6217488d885b0dca158c95a8183273e08b242dc6c1273e4e023ecc1ef0d620cc405b82ff0d5a0fa436093590fb252245bd47d983de1ac49ac8331016e0bfc35683e90d8252240f786b1066202dc17f86ad07d2310c6208b350e4a2a3a1f4c3e9172631149ac86c529110fa643c83e90d8a20a21f4c553273d07be198835305fe02dc0f7887905fe1f645c983e918891f6641486c512d2074c5e047ab825a09f20f7c1ef0f561b6426d87d90a79127624e8b5a8fb30d4c05b83310ac61b04059885b0fb20d6c372866703a6) (ReplayFast.packedGroup 6 0x22be0e981cd0a3227fa449cb4f03a62d922f3c3570e3115ee0e286a10d1e152c2af91f30af60d5445d801710ca132437f857d23564cea0e2c8e7038a2fac5b08bef17e62b3c0c3820105be0c94422889317e1071647385e70a9e22f487981c517f22ff4568861f106a213c85c8bfb0c7636cc81b8b1e838b239c0e283c396ce2dac55e861f0785226e00b8e5d05a618d4486894520e6132c25f84632806226c30945e78bce2fbc5f988af25ce2b3a457c54b0bce2e7c45c81d317d9179e45788bd11ce43cc2f3890997421ef60e98bf68bcf153c26b89290f7a2ea45638ba30c3e53042f3884d0ac624223dec7bd0c3e074c56947bd8f7a135c2a78835109e42e40e9854f1806499c2f34929974a074c60049138b723c22473c8e70a951ef6a4d87bc91cf005c37f863526a6243448988e70cc2132c23192470c2654e4128868118f6070438c491380821b6a486c01726a618d437f86790cf6008c38c86f3284650f433081c1055a463a484cddd21722e9a479d4750c11239e00b82d50c1237743d6947527b6127ca5448cd848e3b5245fc5ad27f922f631a919a9173132437f86350cc2008c30481af0b5a3d6a457d08d16d5152e457854b0d421a3c37f863526a61c647e6837506e6175c2e18f49104a15822a5c8af0a962e744a386a10d1e1bfc31a87191f9a07042eb82ad0b8620945f1851903aa27e2412c0170dfe15ec9518f3a8b870ab40f8853528b9152e45785c317d62fbc2a5861d16c218d47e685d7048e1a8438c835705be153c99545c3915e22e41e5861d0d4218d418e87191f9a0d5c2eb8247117a170c412911b2459170e1e5861d1d82170c0ff8a7c917b2d8c5b48ec1105a200c3f348b9974a18d428c919b1402075460045d7a48e175ca1148af8c120c7600b8ddd0f5a070431d86a70dfe16b4a3a93db2902414429a844726123c749fe831d003e0b540b786d7231a198244fc5ad28ea520482884470062426a44dc6810e311a0e1ab834c8a6b1a0c9db8535249d22461a9839e903b02c443d805527d11d5637f87548d932fcc97d8c0a8d73005c815461b8aba1b6a2ebc5b3287d02fe12380be8ad71aa495a93c711cd153ea7586c50a9e2d3c38186c30eaa2d8a2a7c6c516c219bc2a790b31d01153e362856b16ca53ac2a78b6b0dfa1b243e3881d0bae158c2c984ab0c6a37641ab90c90715175e36294eb0a9e22ec5b5456b8d8a153c2888b6a8a9f42343628b60802f15ac00b433988023f92160c3a3221900960f98f60802f0b047a38339004a0b0400b88f30d32505a00bc2c1067200940b18949121a147c00b925312b61a54035c1310ba9005e012801706ae0dc44ad8695217a158c03586b912950ce6160889b0a260b04466833912910fae11c8c78870337f42c78dfa8583143c28b88cd133a0b0419cc54f1ee10b060e7889e80df0d0c1ca406b80de01ac7c8412782d2059463740219db6360411d8ed0802f005c010914881af156c13940d5a1ce1ca4878406d89060faa034c57311cd008628b8025117e049c0ff894f0bf2008400b83391e8e009445f8127117a01b403489510d2e035418680d70e4608fc11c8dca81af005c012802101aa24341868685117a0d6c38c895a81ab008401288bd00da01ac06a835706661aac4ad835b1219035600b802106723d1c01288bf117a254485c8853105621343d88697024e058c06b80d500da01ac034872305820aec11f8f9f0472365c6e581a50bae0e04012890d05be0d2c12394228baf0bd401285a10bae12444d094151219049e00b8021067201bc03681270d5e18cc6d74127804a3d1c4a890b9109a42cc86f82f280430094093802112aa15ae35f8016843f187430d4127a3a6005a010c56b002f0084093889f0a2e005a093c017024e145c4894127843e005c01085170a1e22bca0f88cc8043058c44840179172049c10f8f470042005c4a4813d1caa153c28988cc917301ac0348181115a226a10fc06b00d222e410f81809173181c44d8891912222e245ec9290bfe24e44f8893d0c0622f449b832505be24224fbcda70d0e4b2a4f8c607125127763098619055e518a4edc6330c1105461bc8150868b0d14a01824a939b273475d49d7832e065400149cf80820a0a4e6c199032a395a074c0e91d2e03dc74440e981d203ac7fb425b84b639ba4d8c041051526461bd8f37070926260278991010e032c99381e1230d10764c4814c801b53f4006841c93430244882499b8d1a14d629a849f276d266694593a49323013c0f08603041d262e34684e189c613840194989892255ca4b7cd751e3e17324b5c473252d25a602a820e92771344330492d8d821b145cd424d83be0a5c126492b834606946c949258b6a094c30a490f8aae04d446c49018136371a47ac091233d16fe2d181ff0b7d23be8429279259523861f1861691bb1a0430a48d78aae3e5246ad39b27e9221e0de925f21b921b683691fc900b00e4076816b00f51e4e049828f22211dc67be82ee8dbb1c9c8d8942c848b4504122452b8c3e0af40fd81e8821711e40858474895f12bc615862115f512be30f861d15bd07be0ff897d270502de32a9424814711049484041808207bc05b80a3095e14ac5c891d7188631540c386d3026a50243c9879b168a201c88d86b10ee1181634d8565214d028e051852b83a612ba051c0b70082)) (q (ReplayFast.packedGroup 6 0x2a7a705ca8f0aca2a32703c1c10709380e06483849c0310047e245af8d5a16bc2fb49cd939a4dfa4f4c5dd13d137367008dcd080210148124e01a046380420190208f0b16b43c24def916a4dfc2008de99cc63b1c00147859dd61e140194de787c63e6c9664de5a6f23c3c2008f169bc3123c2428e169b1b10142018ffc9aff4dd46c64d7d9afa08e46bf4dd3805e0f7a60fc633117d27364e6823b183d373670183ff1c0d3686a1d84469b3f512c19594249b3b37346e443019b3a36841808d9e9b9f4f6ca1286089b9b3f5c2018fda910338444408e1893a3185430b809d0d711c964d98a03140a277c4e88725140d36fe1488dbe9b97118c9f64dc788da0f626e1cfb508063ee26dfc0ef047a36f6164917500f536d67fa8ff30802378a19cc3391b6936ee6df8dc307fe36f26dacdd31b9a0ffc6e74339867210142018fe086730ce47f44daf9bce0ffc6f441d781da075a6d0c40508023daa317c62f1b4238546fd4da380f20bea6d0d37307fe37d26cbc54d1879365611f8d3e9b274f7c413c1950f890ace15986f484f71adc426884f104e09ea275c67109d5363e4b08dc89b172bb48fc8a969b0b2584940828a9b0342cc6bdc1ff1f5935de6d690290cc123ae15c865511d60e2a6b0c23520520ac41254c4d847a31322c3c5890b0d288e0e28bf48f07288c3c1493b8e1624ea0d5c6630355054e2428152873303b41cc4d5f8372063a6adc4c920b530360e28c0c8afb1c042be42238446185269fc06121d933f62b18ef2851303bc14441e98c3e07a2151c403054506ae36381aa84bb0ae412e4cc581e65482005c1a90015054e0d481528e270a7c3894cc38d8a3dd2648c3c9078e2822647c1950c9931ee2ac8c2c98bb1b4c1414c538aae4032626c29126d930a62c49200969b0d4c5a686fa983f396475e4b178aae2c5a594c5530ab22ca2603c5570aa62cd2542c5590aa62a12318c4930c6130062ab8559164d2e4e2ab8b92976315645d84bf98aa6155c61f4bf78aae154c547477185ba04d41e5877097df155c09a904697a703f47cb461197a618425f5c5571ed92f5e7b08b3c97a719b42734bcd948e1b8a5e3c38507352f165a68282975f1a6416e8131226d2dfe9998b7e9737029c23c42cb85960d4c1cd437786ee19049694b938ab22a025bfc231054a0a0a5b8c6910b4e4e425aec1c10b152d665d686211591047e999811e96af18dc7304155866a0dbc0aa8328944b07340e98a24969b3e5c1434b25899612fc070457d8d560de42be86f69633156c36d4b178ab2305a585d08d15cd295e9f98232949707c430b458389b6160c9be4a37819203342c543bb86a60eea4adc37906ee130626084cf01c123861418969050d237601190dc907f1a542a3856524c512e631084b88aef15342bb47c9a2661f248ab47e586de03823c4cf3d21b64c7a3c2c4dd12b5199e16e920a8c8f0d8ca008565030e20fc4374185830a07146098c0b16462dac3238c0517e60d8c171866717fa0714609836317e6136c2a994190f0a1e6c81c94bb1081191e5b581c51826302c5f9864717fa50643cd911b0fc9191e171869d0a9e061c26b88430f661edc41c880d0b46191c95047859816153c5f3861d14ad199e34e854f2802159426b886f268620242d18eed0c8f199c60745498a92135c7bb87c48adb136ca24424d96d62fcca4d80c103960f043648bfd088249c20c2cb0b14961a64856884d10961ec43d38b1706c60b8c727837f269e0c142b1884328ee050c0c2856d0c8e09342ab855317d909360d9854f216209343c2874f1d3a447a323c7b128ee091c4218625146e136c9ed88dd11c214322b6d0ad109a1ec4a3b8843030e060c171884b0f4e1a641b183051c9e0dfc249934f0366158c2c68b190ada156c95a456d8a9e191c858824d0ada205c3c44b19a16650645f74b1794962c2c856884d216650645b04b0b9616292a588d0b312352c2e0e28eab17e92c160e98c0695df091c37d4a4b838a2c945908a4b16092b4e222861294ab1c3c1cf4a4ba91a292a323c5570a9a2faa1f6c6450c8e038215bc3ed16220fb415b8b4e87db0fb41ac8a5516492a9614381e512d1170e37f86350b861c6254cd0b32761175e15685d694fb0b5c84e4a7583f64062536c35725f129ae16e832494af1b343d2938314fd28de0c38bf88b87170c2eb419b83361e72514c55316c922be2c088ae8b0f161c0704a15942a11342258e90942b403c22a8e9493e33d3479a823f1b350c9e3548587064d26861008a36933b06f4286499985ae0d163768344920303ec05745bfa66a16fa00bc0171201262e00b898a89c3005c2704977802e266231fc0170c7d235600b88d481a3005c06843b9802e0ee22d7c0170b5d256e00b89768727005c1c941ad802e06b21a2c0170689255600b90fc92a3005ca7942cb802e0b2a4a7c0172805252e00b92b29293005c9e04947802e4e6a49ec01725e924e600b9308926f005c8d54929802e48ea487c0172111038600b80e08067005c01948eb86ae092a45dc61f1175239e1e589f89177080448748b9855a1c62457c6a90ee507163aa81c491271604475454ba11a2d820e2c0170a96071416882490dda0d142f3c4cb05ae15ee31a8944838b0714350857b17d62d845f7818714ee07fc2f388448af707142bd8893121222bc7c1851913d5) (q (ReplayFast.packedGroup 6 0x17e422b924d0d6a213400993e90886011418485590782169c3f690b30e1a39446c586350752184c217845909564f8c6d743099502184456d40458bf2115c92686b5109a42cc00993e908861fb430183c10b4e42847d6804505ba1b2c611861103ea04a448d8adb15d22b3c472816706121894309842f0a262b94259819908b5115e7558c011ee1110e386835305a619a437d8251252e1ba4064857b178d088e1d4822305a64f321e9c0ff05150ea631a942486831adc42690b323f2483c594866f22890c2610e884b0f4e214c41585db07ce0c22111c70f0b4e50f4a6186350af624ec732894f0aea4772090ce5110be1b14532409b86ae48b2009c09b0026048402093e907a61a4474a861a82431acc04d8013067e04849f483d3008236146cf85a71d520f04a6186910446394c1be824707521e1416d86bb109a0d043d887ff1cae0d2c73143a99b3e1acc19f93e907a61a445a58e950d6a1b6c2338725259904869f4804107a2169c75494c30d220484354822304a20b1a1a0d3e9109a1ffc1e08507161104862208da70176094c01984e125324b2c09083a8838745741a040138e424fa404d837d0b4e530c34886b30f12004c26d804107b641fc175868d0d261ab422b833f0d6a3a5436d8725259a110c978852f0a660a2c49b939303851c9642590390c4a1954145896126c62f3452940138d66026c3c4872127d2169c34880411ca641fc17585f91cca3a5471a86db0ac20cfc1be93930a264ffc01480130e4a401480384031be51eee36c828a8e431c843c4c42127d11c862eb93e90b4e1a441ed907f05d630b21c1c63507060ebc9664529837603821c1c635118a4b3204dc5f90b4e1a4404d83831b4e157432883550db50e0e359878927d2026c541833f07824cdc426884b21661ffc404903919422bd42838d9f27d2180c2d3852926c643749e783831612395a294c51f21e61c84a71817b269228dc5cb81831be218949668ea7085e1eec36f85291c6d37c681c86e71c6e4b1c7144af5a1e61f5427387e70cea483c57a4ca1a756141c5348a4f1c1637c2541c6910c6a4b34233835511951e26348847f013518460fc8f60886f169c70c8e550c1e10da170c6350dfe39d204dd3e907820b845a586b5109a1ffc541809b19423e643088e510fa9026e54186b327d20cfc2d5860305c22d2c35a88570f96212c81c884d0ffe41fc6cf83c11d323a7474f809b00a24d8c32e865f0f113a7e9f482e116961ad474c88570f96212c81c86530ca21e2684687d516b21e2455a8621164d3a7636592e918453a665418ca18d220d5406b4c23947618845404a838d664fa419f860305c22d2c35a884d0ffe41fc43d8d9f0782169c6508f9918462a0c74c936300a2033a74cc65d0caa39d2650d3e90b56169c3858e750c6e398470c4a83950618848468a3a95072a043f38a8285c318d437f82e11ce9308e9cf8e510d86328461180a115e93a1e2b1852f1d0d3a56328865d259a4bc41454e87843218949664a73a5e24b32529c8570f9621343d88a5314ca40d453940cf87b6033a3eac7d517813a062d3869107b6386405b88ff277d39d69668e650cc24f247304e6fa6664d8a732c653209a4b3258cc70f1631398e52d87e714b92ace30e861f156528e630e861f14712dce5b986211581396634a86c1215a45144268a412162187451c453d8ab614f205bd3cd016d29065208621150d395e9de8fb09cab5094966825701be3982729c2530445392e8fa912308ed219e83286d923ea219a4ecc0b1015e006c4ec4e49899a1822722c1770a19175e31a86ff0d52175c127421f94b6297c10f8a588baf0b1c2eb86f28c9f1c0c1b9864e859b032c16682ad178a0a1c238866093371a9c321836b133641ca721c1fb1ecd39063448685058e0944a11437586e60dd449ec4c11d35161618d83750b0a24f245cc635248e184c34088b89bdb1bfc31a85a7284a4b346d7844301964f8c30184d29b5f4c446d0c5ab04ad266e2978f36920b1a9c2d6890513360daa6c6cded1b1a36ba616c4db1e952b862a98c60917322e41634ad38ab230ba364cc2b0d9110de6d08e18831f03740c742c78dfe18d45698718856713e41634237846e10dc15946f9a78640f40dd86f893b303240c646f7831e06e40dd86f686b3279c1ac89d895a748fc37943ab80760eaa4e8c1ad0c291ae65708c2c8137274404d86b915a600ca462c6ff287e111c3e080dd118938fe3328f669c6338c470c4d978aae365a71ec5570a9a2b8a2e1c6ff0c6a1aa43aa85c29c771bfc31a85c38b861bca71cc24703060fba616cc2d0c422bf2716c8350c2238b271bcf69176d12a621e84a89c6b0f8c90486129c6300b417e410b8992416ca81810a9c370f8c70d80311c61239e4fd88e7140138ce08280e089cb20dc7b7933f1032139210dc5b304363842718c5b31c3138be31782b69c5b1b043618c3c9c532cd41ae8bb8982f305c30e861f15b530ae7148c2b188d305e5738621182d38ae2ab854d18752c26a76938506b60d745844c2b878a0f246154e29878e0f2460d4e27839e07345e84e25944e074c4fa4e1b87f63e6c1f180df149538669d18612819f25249d180ce93e728944f94e1788ce1b6a70ac6c30d8a2e2a4bbd4d512ed384621f8618984b30fc1e28c249c1f0f1c1e48c149c1b2a5c53289c31f06) (ReplayFast.packedGroup 6 0x14d48468b268afb18942ef41ab8c3a05840f981aa8a6b05840f994b685c31bfc99d427b8d0e14d20cdc84d21661ec46c94161802605840cd8b1704f615f43c78f0484f7004c0b0819b162e09ec1708041126a19947b88c4906ee1bfc3768151126e038414580fd26751996856884d21661ec46c9908d16f917ce7928f9322ad15f60b08013162e066c45e866f02c2004c58b90ad109a42cc3d88d931ee22df213dc19b02c2004c58b8f7102c2004c60b8b3700821a6435b884d10ae1ec43e5903516f9066e10f801302c22ec40cd422d80820d520cdcf71177505860b08f9904f6087c7b88bad03a630520b0c27b02c2155c0cd8b6e82c309ec11680130cca05847828135183a2dbc3629093263630620b0c6b9086e05842f9885e886f1c2c355857d0c6a4d4c21b485f95162ddc61881d8904b07145f446b9917a1ae23b8c13505e616e47bc4665a15a21343d890b31ca209ec10f86650ee2364c3ff90b31dd22dba3b8d0ad109a1ec485985b91b2639e45b74665975a3cb45a8427b8ab21874a42827b0796296c362885e886f0ddc41286f2845b1dc4332887b045a087c359833f03fe521467884370dfe3904583890505be0c94596489f8b9e182243dc7710cca21ec1168b3090f719943b890ad109a42cc6bd8665291a2c1a3b8c61d290a19963328a4d0d32087c53386b7109a1ec44ae857114b119962ac861d04f60f2c52791430d8a296a2ebc7550bad198e1238f2484f709ec332866311e10f1e2ac861d0ee10e5e1e383968fdb282c50983c514011f5e64888e68fab0b7436090628fa704d4782479da5ce38f2261ce5d1d3624ec261894f25f11e263868a7c8b6716cc70847858c66227a165c0c505951dce368933c8edf156c3b7430b8b4e0c2a318c2a10c611a1607a950e8bb70b4c5a64341826a1f5a116c1ff1ec1087e10f822d0c6a19a472e8e9b01fa0d12198c3430a361822116c21f05a21a141a080130bb60cc4542822c8ebb1d5418e45db886e5212116d2e7146608b45184437886e4d1c5594341843e0b44009868522f20d041988a61045a29421a0c01322f20d0434c8b2b156e51ac58684ed8c42330a1a0c01309da45e48a283410bb51a1610f931b00261acc28786088bb71b1456044ed96e61adc16f884d2166483c2764217842e24fa10fc21f0bb61f4c3428725a11a2a5a0b0c61d15162ddc60e81ff05be04d476a91370306061c9f081608bb7087c009875a843f1d7400985db0e4a1dcc10f45db8eba176c3c28e51290a2a123c2c5db0eba187410fd0ad109a42cc34a879d0f0a502410f478583fe19da2edd0ad109a1ec400985db0df6091c7028335211a2df4a3b8b368ebb42b442690b30a261d743c286950f121e74098806b1ea607fc52c479d96de5234540478993c2502450447858eba1dce30e9485172639423aec51300261c9658b891d227a27948478b7c8e43032c701839a8d2737147e3883e8c23189475245db802618442ed86b925ce521452241ab835638fc8a246858c3a52122edc6110026176ca428ef1182d1846009861115fa2aa40fc86b918f6486a337cf7118911846009861115ba0b84a1b46118c2242b442690b30d2a1b0458b9145182e07e473c4611950e2a442aa8e588bb72e4c72c457b9b7210047da44ed95ce506455b44e783fe29aa21bcd7b15650f6e7078c24870724741008166866328e452042e1a11a305a15fc15925c2144c51b40138bf2004a090c625283501a62d3861916ae5092022cb831e8a30f2009c013008a01042d5804500d21a4435993e90b4e180c06783c11d2a36141a3811f04e6035c2a28e6527c60e0c35d884d21661ec43ff8121057e04ec17091ef0f3a3b746c1823b14b50b8609688151b26286215fc6b3057e1a544f6940716a5048627687e70661004e00993e9008a169c02080690c063a5471a8f330a2615843aa84db25c63a1c84687d4808b1acc1ed8045019f180c28f404587b64fa403480451bda0b82022c603019e0f6c9f483c10b4e01a40098e3506ae169ca6186910d620564022868b25c251749d489292849011635888ff0d1a13547cc86bb109a215c42787ff0f9638b42738e9d16b2492c0e98044819f033c00986ab0e31033e9f485a70c0616ac71a811f27d2169c301907f019e014400f83a50b560f0440e8013086e160c0c689cd02410f6e30183da8ae71a3429ac5350c2514ce06f90c087b74fa41ed806906aa169c34880b70e16386406b93be88b34dac4b7445789f23b5a221c4ef0b3d0e4606580df09a625121b8d08d14ed0c6e19a8a5486131ac42ad85730ee501a63018013061217e49f483a500d20c6c83f83db0b4e1acc3868371019e02dc70c8051277e147c3ae818086e301a42b086b30026169c9f483db1c6a01a470c94610a622f2a18dc013066a1acc28f8069802601a4184c5a727d21a4433480571c0a4be47d0830d062e4692111c371063501a69f483c10b4e004c2fc82d10c0616ac83f811f00d202dc067805126c60482034c5ab00261c3c9f482230db20e44034412197261aec090884d0ffe3a72034d3e90b56169c70c93bf0c0617e47408685062201a2111c6910e1e169c58c80b7277e3862099cb850fce2dea022d3a115c9004e22b8045164e293c60085f9249a16ac00993e9088621ec55a862103f202847288c99167a04cc1118b34808b)))) (q (q (ReplayFast.packedGroup 6 0xade04e83bd088e169c06f80cd01ba274498883bd088e03342d3809d01ba274406f8da081d7027407585c7056e21ac250c44701be033425042b78c021c4c12c80eb0b96093c0c786030bf20f8c08e8a5523963e5c5358905056e28641838db5139a08f40cb8daa94d71954137942494ab047412c80eb0b96093c0c786030bf20f8c16a8a5514d6400c8039005120a03646b18e8e94d70adc31781ed1ac605ec5cb4a558d22194c268942504ea158490f4905a0063f4c8028df31fe200f41488401047a4db2389d2f9067d128606e890481d7093c30086030bf20f8c00993e91cc2413406684a120aa4a5c5358669067e25ec52a900b1fa640146f98e8f1cae03ac201871294d74fa403485ab11d5063e0c7802f0321063e0c7844694cf2b0c3108b7494cb081c102803294b31b043d58cb8883f107c55c4a5794e2298c1ad8aac94ab3ee46fd8fdb202e407c11d93b294a717e430183e2949b019c04a8489222108e614882391f7929260798263039a0b0a523caf703aa28d651a8a6f03f22b2a423c847011129160e78af6944b058c51281cf179d06f635086fd09f206f47364a41a0c22b9a51fc6510db526860ff89a0812f025c04e847891d723ac72a480b98b62d0410e8a9c86a30b7c0c38495068210bc1a882472465125609a8187092a202c95045bf8b7e4e0a51ec65f08f90ace06580c906f506f60de82b29477213442588092072048251cc4810896440a519c74b21c6123ca7d8eae88c7118c36d4a19948e2922505c01b1ba526064c084469413155c4db43d3a3ea0f4c04549ed8196490a4f0c62b205237624ebc1cf039a2e8a4e6ce931ad61004748496597520734502493f80c2019c6fb493d9ce205a42008f588af715ec7d949299fae123c7ee48b59e063bf41ff8efe89734afc8ac8286852f2b6415e84b883bf077c14b84b0910337a445a83ff13ae399c76546b991023882068c15d0d72034411848819102100c2029026922715747a446b98d621ae2486c55d08820bf2482d31113a123c609a8133212e427a475c60d0c1e4e1a473d2e52599237e02e803291a7169c47f48c58b4e369a08fc1e1023d22fe1e883d7128d21ee09a8c4890f307fc5554865826a2a5242fc13515d5216e36086c51589190e32188be84470d4c111482d8aa6155c57244e5879213923e8c6a50d1e295c194479d86de057c194478f936a0f2c4db470f840207fc4d646b985d24fda337cde51afd19b630f866c8a5b010429688328cdb08047b344e589ca19ac33690a90b8116ee2d185bb293e20b43368ef88caf3efc7e084031b751936220908511be386400e91728be710f45254535835a24f2015d48f0c3219149db4019803200ac1ef93fa89bf1bfc31a933b0e321bcc0e08b2487db0fb4003443f887e00ca228c58b225652e21b5c58f15ed09e60188ed884e3082c10f418b8c3e390a099c1870c99042e38683531065011629a80450266042c48686ff0c6a01041278c2911960b341bd4133808a09c41b5810b026609e417c845110f2137a099c04121e639440c581d30265062e856884d216601140c5908d16123b845dc4133a15a215c3e5884d0ffe42cc9ac82ed122607cc2f9813286d709c429a810b06d614b6220855d27a2136c4b291df259606ec2968479014e25440d687d08a5b195c3e88b2486d709c429a810b0aba4f44020883284f3301c42d42718a6a042c12b850f0e1d095e264870b0c664f6c330802304e206ba0c5cbb728322c52095c86509921c2c2af84411066421423c8057014e09fc13c866107de0ee40c581ac82171aec0228535021618d409592e70dfe131433088570f9623ac5588a351ec104ae09585350216104c87992e70d76213485982571af616dc37f86350d522164379836b0ac610bc51d852d147904ae45e810b8d720114095810b205e199e8468ac903a62b92117c56313ed04ae34a86990cdd042e085812b0d6e213485992e715da506455d412ba15a213402286c10b6e1acc29a812b0f3a42c4728833f0416146c210813b02ce3bf42dc8ed2825717fc333410b8a6a1324385855f0e1e16b49ed944b0d72167c2b184f509ee08ba022c12b0a6a226c29a878f06a61c3472e8833021643cc42d86990089216e7b88b3c808b43cc08586b7109a3dc43d890b3271601140f98aee90671574220861b0cfa19ec29d92991b4e06ec31c81ad164a2e6a3c7c89b09923a6c31c92f91c0e1422387c6b30b6e182235cd2e70d7104ae095810b0a6a4b9c33286b9a11a2bb2337d2e71575199631a8789068904866e2812111a50cc6647909e84af3dc455a410b8e1a042c29a90ad109a1b0412b83530662199487988328ccb14d4386825706a60cc408590ad109a1ec485986cb0cca3d846bd81f30df6091ca3b885a8ccb0b4c38690ad109640e42ef8f710d262cd22efd08d16650cc630d867d0cf6199212bc10b215a213436085df10663fe42a98a3e821714d40858257099218cc74d4257821616dc35983311c09042e29a870f0abe16dc264866f0bfe16b431993db27c61e2412b801d0152042a337c5350d8242b442685df10661acc2db854d0cce46d47fc46678992421421086088ccb369c9658625271d177e29a861f0bbe42b442687b11ec216dca3c94771086091c0c1818707de46d22efc6951462076455745358a6a1a6433381608a6b) (q (ReplayFast.packedGroup 6 0x1140598edf05c62fdc0f4826717f201140598c071af61e8440c8db10bfa314a133c1e9180e099c452869d21e63e64a66836304da1b8c43787b128ee38e4421426d9f3243cc31288c484cf099c5fc85f90a8a43cc30188ae84cf07a402280b30bfa314c36594cd03de2fda0f4c54503d23b7c0598267105a09b44529211065909b6133882d0a8a07a476f80b3215a1a544259039057a158c85385ed0e1a3ccc136432da5ce2fe215ed0f31f3215140f48edf01664b2c4fb867d0c4a4aec15e4267865a2fe42a281e91dbe099c059432da1e63e642a281e91dbe02cc4af9211114a42b44259039017702e42d380bb04a64b741eb84e0857b17b41bf426da05e2fe2133d4c917ed07a6171834104ce314c5fb82bd03f209b45fc85a31b6207a441787a5069109b61338c5304da2134196426d97ee0d040fc82bd0d961e2c859826d06930664179432da1720cb21a0c26706920d4ca668bf705be20b4629920f0f421e9440c88571b6242e45fc832d8c0202ca133c32d06920d4c13385f11149099ea66882d04ce2fe42fd80b31cd607e45fb4267a99a20b47cc90f30d96080489987a110322fdc13385bd07821684326432d9d6e0b8e020882c842f04d409689fa842704b44db416d944a27ca08cc43d23b64b32050d4090f36201c88d92a111824a92021c04317b202840e98c62814302841ab804317b22e641ad925318d502866258b9928121e6c88d94150306061c9f08c5a80872e640b68b49042631ac1b1869d01420464555869105c60d4c12c804318b62c646318c4b28321e6c81c87a722362104371830528ee159c10b40438086312a109cc4b00861d5462d404382da2d24050811928321e8c3b2879b2236201c09a869106a622041718259134a061c26b854907264a842939415033e06a424583610085046608c8c5b02da2d2417186c5030e312c26b821318d61a741b188430f661edc3dc8839101a21d42d092a1085e457c30942138426028416986350985084e625811918b6061c0b68b4918c6191c6358341116e505208ccc4b0142319c4d4810b185e18742aa832c8143104c6338691292605b45a48c4b0426318c2a98aff0b4e1534617881d0c420284001896f022e04647a587d518d515361098c630aa605b45a489a90cca31ac34e85c118b615342b28ef710e210bc47345c18b4e157422084db1c61104ea49816d16920b741098c630aa62bfc30f93410b820bc461787a50d9a1b043618c6b0826316a2e0c5590892312ca498d710b670bc47c687a30b8213ae40184ea8a9b135c16e908b10021cec1788f0b27e1084e289821318b605b45a48a2d025a246c3d18803213e312a109caff02da2d249f092d90306144c6178ad323ce28b20b6cb99042630bc2a68aff0c422b4c362879f0a9a2bfc5cc82df02d915362a6856d866a38122a6cb9905be084c5698c2f145a04b43e2879b0f46446c3b283930306061c62d93e1039e318a1c9c6830fe1084e5cc821318b6312ca4981ca8427084c4d4810a865b21e4661421397320e4c6338aff2682187c10982471daa060c0c3856d18b5084e5cc854d18b6084c1f780bb0882060c94286890d02185c4228357065915365cc83d18a9a330a1c9cb9913521a442d3889727220e4c9f480b903e6299462d85b3030e23321c9c9a907820f4462594930726152462d489795fe2aac5cc81f9112e1b6445982471daa060c0c38c5b0882477a459caab15fe07e42d388b2912f2aac5cc8aff03f2169c44b8247116748cc05d842f18b61254625489795562e640fc86911daa061c62d870d0c3522062a9854d18c62c6462d47f1833e028497c8afe82db483c5554043808605b23f7c91d008a114a3f5c60103891dc62e583d88e27152453145f5951207e456f43f1a4720fc480a85d31fa914f68ec8aa703f22bea276d2ad0e5911763ff90b328e20afe2ab877085771c4c08e42b786c617d214bc6010c060a5c0098b6b0c02004c301842f049e304c53f8be70bf2303c15b8ad90d364fa41e082bf0576027c3348ba906b6116c43a86e30c4a5094123922d1d162fca22dc7a50f72364a15fc7ef0fd6422c88d8d9325f22ea215dcbe70ab21a6c4ab8953085e116c97c8ba9057650245f942bb86b61e6c85990390f8e455c15d8685214d0ade2ac93b10c4202843d087f1112e117214bc1f30c0618042fc829716d22dac85c884d21660bcc09a8b60852f07cc12786010c0617e404e82b722661e9442b8a1903e644cc3cd90390a9e29bc6098a7f17ce2ea460782971cf60d6c0e9869b040e08140c190a7180a13842b1853c856f07cc12786030bf20adc0f986030c022f9c2ac92f909da2b6215bce6b182222cc0dfd13316d9063e07582b7049e1804301818f040e172c0f985f907c60274348894713a206fc3298bd320b2509413a92f90b3a0b6c34584d311020afc17687a510ae286635b90ad143122063458a6f057f37bc15f8876837f0adc4e88a6b01d60ba416d824f0c02180c0c785cb03e617e41f1869125f2295451b94250cc2459c385858b037e0ca48bd8f09110229ba51bc60f00822f1451f8595146d295634581f307c6295497181ed068e18bc537cba917fa304ca6e8b6a94ab0b6c0f98f0893a3027407582b7040e251c3008603031e17e41f1849f25f2274250cc697182127460668f970d164b8c43b8347172d) (ReplayFast.packedGroup 6 0x2b47ea84fd085a44940398fd720e23e747e58e7704c603620a9c1371b92058c891413780e210e409b8e77032e4a147bf413780e205ac76e80530872044c0b18136800300047bf82210273065c73b400180020324a77411b89ea3f5a019c4f502a63f5a005c4811fb10006000800b1fae088473b827d02723f540198fdb08aa03fc7e5815d05863f7c3a187f50e6e046a161c06700663f6c241845505c63f4c0ae80e3058635e42c682bd857a12da171c0ff1f96023c0ae80331fb6038c14981a70e7d0b0e0198fdb08aa057429081971efe14dc36e8fd8827309f41108e7700663f6c0288423027209f407f8fcb044239dc0198fdb00163f5c241815d01c60b0c7ce914f0fbd0b0e13e80011a0a108c02884f709de1a342e4923484fb002c7eb827d00010af63fb910f0e3509f66e4803302a63f6a110c0331fb600040058fd701f237240a9c4f907323d02063c5cb26c5002e27a80018016000205ec41509f613c43ab400b80663f6c2c78fdc80033f740008fd7001639dc047806700663f6c0ae8685017a00cc7ed848502ba031c6e480ff1f960a3c7e482bd0fee443c307942d1fb1031e0d480331fb612140ae80e3019a031c3fb8813096e112422684551fb23f546c48e60818f01c40ae80331fb6443c890871702c610e40b58edd02261c6c8dc8fd4817b3f7c033815d00663f6c05e8e130fee1fcc06388110c52054a063c15d221e0d7a05ec08f00663f6c0ae8684801700047eb8fdd00163f6407c8dc900663f6c7ee80c7017a3f52063ca390fea1f8c38f40bd9fb20e9c0d480fb1f96019c0198fdb090a057407180bd1f92031c3c940bd80ae3f6407d80f900663f6c05e822104ee269a110cdc926c60eac7ce40bd874e00cc7ed848502ba4dc201bc60f1fbd002e0198fdb090a057407184bd00ce00cc7ed848502ba1fdc3f9910f006e364400540019fba00041108fd9017a39dc01bc0fb006d02f67ee800104423f6405e8dc901fe00de7e58295051e00dc7ef40bd84423f6405e80331fb612140ae80e304fa1ca439988110ff6434a13ec07102ba0b0a110c0331fb612140ae82210fee1fd489087e304fa3f2c07d80ff1cee3724161c2e30e2d09f60198fdb05260a547e98fdf04fa245c29085231abe3dfa110c15d00663f6c07184b7089a39dc07d946d1f9500060198fdb1fba12141108e7701f20af46e480331fb6057407182e300c21fdc3f991210016000403e42bd82ba00cc7ed80e3097908860198fdb1fba12140ae80e3011e13f47a080630366088213ec0b51fa9088641180c30fe6148425b8449089a41447ec415d82ba0ff40198fdb019a088405a85e11faa0af41f180ff01f23f6450a8fcb1cee046c39a87cd0e3d08860ae80cd1a0a3f7c16183411faa49741d6827d0b9e27a42f284fd1e8208847e580fb1cee066476e936b1e3d08860318fdd1fbe038c06480cb018a0ae41108e7700ae251c4c883951fa61f044a08630844300cc7ed8fdf052a3f7424380e3011e08844c2434185863f740198fdb090e038c2028dc901fe03e47e58e7708aa046c2c7930a858713d40aec3fd00663f6c0718d9d1fae03fc07c806709060ffc7e58e771faa023c16187350e6e0d047ef829522c6002c0ae434181fe3f2c03380331fb6120c07c8e77011e0b0c39a8cc51fa61cf43fd87cd0f021cdc02880e306820d847ee83491fb21c9c29091a31af10d2607f8fcb01f239dc04780e30c1e3f24147834922c63e740d2912502ea3d021b0c0ff1f9603e473b805100663f6c16187350f020d0439e87fb0906038c2c784ba86931e0497f434180663f6c224844d1fb20ebc30783dd1f92172c97f8f9c8587014408d8139889211349778fd882371f7c0cc8f9d1dba05ec89240378c1e3f22019c0330ca63f7a019c1011b9203f473b803701c604e40198fdd05860c1c08d807d09f210e208dc2c31fae12440198fdd02063f2c14a81011b92018407e8e77011e038c394811b1046068c7bf42c3806613d47ee403381fa39dc19681a901fa39dc04781011b92124c07181031f960a5409c8fd500c226ac8908625221e0b0c183834104da0314682805909fa3d0427884fb120e07940838033076a3f64947825910d50d0608082e389fa10e2161cdc90e2e10e427e83f11fad046e39481031f960a540808dc900c203f473b808f01c60b0c66288231fa606947a0811b262d0b0e0718103020203f473b81391faa0b0c06680c51a0a12442468fd71fb20ed44bc84c703320f8c8378edd0a0217749b5863e85871cc43cc872b0e6e44847e582951b9201849b18f9d03321f7c1318edd089e065c1618fd91efe071c08a89ab1c12124c7ee426d811e372403088230f2200dc7e593631f3a292469f4139827206a40aec1a51fba13e47a0413985c63f5c24881031f960a5431281011b92018407e8e77006e023c07180c91356448409c8d3f100a058c21c826d1dba05748dc41398836040407e8e77020603149b185cb00ba0d0401785af0c12066476e84cb0a3204e21a0c4a5065b066476e42e382063f2c14a81011b9203f473b8037011e038c06680c51a0a102c1d6906f09ea13f42788fdd1e8210e424981a91a7e241c9b1810703ca237a15ecdc91fb63674202925d1fa909b66e4843902d647fc76e42678dfa1a847e6923f0de907a61bb80e0816715140f4826717f2))) (q (ReplayFast.packedGroup 6 0x42bc26f406d804a2a3c5f6800d177217f462081ff01663114360850b182a2dec7958e7b048e060c0c383ef186900360128037001a2b9419b8e04806f0034572802501760d4c384806d05a600da05dc0250bfa02b461f8b35151e02ec6c087a881772ee459a8a8f188226545bd40ad8c020092036c5fd004900de620802507360e7c1ab833b066e284459a869f27760b741828b110f5100ce3038025804a00cc61f40259886009400981f3001e3d8459a40259886003c59a800d15ca0094622869912ea1adc426884b0f6240e405d8b7b186a061c42140259886003c59a8699001a2b940198c3f0d222dec0128f6112ba1adc0f9884d0f6215c45dc90730aba30d40c38aef254900960198c3f001e2cd46218025002500ce6218045001f310c0078bb916f600cc31280370c6a311201bc35b06fd00ce621800f17722dec0198c45006e30fc03682472916310434b81d9151d01b6621800f17722dec0198c45006e30fc355897500da187460a837725a6137c1ab82b91d8901b6621800f17722dec0198c45006e30fca428a8e806f1aaca128247006e4b342179425048e169c348800d15ca25d405988c511163aa461a8947030e1a3495284d51d7d00de00981f322661e6c969911b013500ce5bd8033187e198ca12403396f60d6c85e81a906fe42b442b87cb071625c4006849312e60a540799049109a42cc9c1400f96f6310c1688c45215a21343d890b3001a2b9416f91330f8a07cc37d824706960d5c08e83351fd500365bd8259001a2a3c16f920f0f4220642fe8601220e3102006cc4325ce30fc2fc8c410d2e1adc42690b327622a3a005c9c903f226f2000c00102ba39dc0198fd50016112494b400b801e3b7400581951efe039c7ed80f5001a3f6401b848b035202540078edd015a4a149b48f408017057473b80331faa041c7a08111001602d47ef829505363f2c0868fc88017002c073815d1cee3f5c0368d9d02ea41c2036c00d1fb20e9c88780e700da3f6a088c0e7006e3f6c2c780f5001a3f643fb905c820f003c76e803701ce3f6c2c780f5001a3f6424584bb024a1fda019c00b01ce057473b80371fb6163c0068fd9015a045c6c7400b806e039c7ed858f001a3f64056800b1fae00cc7ea8117082e3722019c03300170ff4073815d1cee00dc7ed858f01ea00347ec8001074e041c7ea806d221e002a083c00d1fb20e9c01b80e71fb6163c07a848b089612dc3fb910f00d9002e3fb800a81cf00dc0d4800d1fb2003c76e80ad020e3f54023811301ce0ff421484111b923f5c076807d22422932073c00f1dba04540898107006e06a40068fd9001e3b7408d8fd701ce293409c874f02220c1a08dc113001a3f6401b848b0352025427e814b1e8241ac031811b238904e60898037035200347ec80e718e22932088cd670221046e0768d8e8227197c3298112820f003c0838edc8017002c94b41078dd2045201bcfdd09ea041c01b811b02ba04e46ce411b806e3f7408384f5001e3b7408d8307033204e64b08e7682373f7424c81070b2e0004269800f1dba11bc08ac1991ced00de01b8fdc81cf039c0768d8f1ced00de27a8fd7001a3f6400780371db9041e27a8fd7001a3f640078edd07fa00de27c942d02ca3d02006c139020e11947ed800d1fba163c24280f50892054c8f1400d8236041c2328fdb089204547ea800d1efe02440d18221032605ec04e8001051a03840e08fd3054200dc305422187fe120c03392f2801b064c0bd810708ca3f6c08a8fd507fe120c07a809d015a00040dd80e1051a13e47a081a50019064e08384651fb604547ea83ff090603d42248fdd0b1e0af20bdc10708ca3f6c08a8fd507fe120c07a8449001e3b74056849f08763f742c784b7032a1fcc7bf8a3303263d020b2d06d1d69041e0838fdb022a3f540568d631b9252740a98728820f04547ea800f1dba02b4000810708220f8c91085f90a261f5c48e4153822a3f54871874b0e363f5c27a8fdd0297003c76e80ad09fa054a08ac14b0002057408a414b88d204e60ae8e7682233ad47a04107822237240ae81068223052c7eb800f1dba01c4088872921c6066473b94270dd214dc7ea830702710446076800f1dba00e403880ad100a01f418383af1c9a04420a5c00f02963b720aec00f0659054ea188f40829706547bf4117a93a461451c400f801e144c09d400b889211a400584b682273f7c14a8fca8223197c9b141079ac639da019c40f1fad003e007851702750046436871a801f3bd40898fd5015a147c0bd81711b923d04076803d001e01f400887290e961d440a582f5020e044468380451aea2fcc7ce85b917d5003e28f81711e8206940bd81131faa341400783071fb6125c27a86530cbe02f47ee8fdf1f96045c24982951b9203b46ba873904da39da008c03d01da02b4000807d0e521cac39990e30e961f3c3fd814b00220f3422480331fb648849cc8fd7027324a491c40338066384c7ee411382263c7a063c6090cbe031a08ad2971ced044e0898f41022a3dfc83f8a0b02a63f5c0ae851f02f637241cc8fdb08de04e20aecd050d4617149b5415380b634148df8f1f022e054c2d28eea82a70eb46f3400f80020ffc2028fd7001e372209bc2630385036608991b8815b058c00081371b9202b47a0816523123b72056c1371b92058c0a98fdb0002) (q (ReplayFast.packedGroup 6 0xbcc0b984eb0f45045e0ce8a0502820a5c03480b3022d06761658141828227142a788bb13f505062db81c5140e050450289df291a06aa0a0c19d13d60d4c2db81c5140e05042a281ab13be07fc661861d13f200dc08589fb13fe23c44fe419d86be0dc4502854f03be27142fe861f1406168c0d583f7033a14aa0efc35f0b6e0714503825913be227444c835b0f9244cc7958e7b0f421e6c123828f034603cc89f903927b6280c34d9315214e189c47a90490962077c394800500fa090a1b8c35f0b6e07145038e6b13bd0d868258cc30d9a0ae40f987b927b20a0a1afc1ff0355084e30e8551083104be0978212835728240d5835f06c226f43c789b7136a18742fe89bf2a2a16ea0d5c9c106c226f41af81ab13690d7e1b8835e8727187c1fb437186e214444dd4371a9ea0e4c4e0870906e2270c350839f135a244c4dc89b705d626ba1cfc9af06c226f41ccc2010c3e330a1b8c361137a0e644d6800b0c3e0dc21ccc3931382244c4dc8353006e26dca8a89bb09ae15942bb89ae87270d844de839313861b04856884d08ba26da1c9c361137a0de6168804486e3330c4d743618c020d7e4e0908d136d0d26005913286834d4c33240d381a60fb2085ce5d02150cb68328e4a807f00e401f400981fa0022003c645000d0c46722851e861300ec6ca42cd856a0b32183c4251b09048e41d812285d704d426b81870aee49a467442e38472144411c8a790a32073c4d942cb8c020a5a161c69906ba1c8a11cc37114fd035601d80d504710af64248c1285430a5c3008b23211a2c7214bcb6705420a5c5d281cd0a32280214bc2a1052e44cc3cd8c0d05860b2c59087a705790b2e19b8e0504150b0e150829722661e6c3d382c3066e35cc77a8ed285870a846068b21057b29ec15b85fd18110a5e14b8c0d057a2c841b181f305a619a437d8a7b12c2091ca25922d26c61ecc19d908b1236280215ec1f3066e29ec2fe81f915aa0b4c33486fb12c239ba150cc0d181635cc89e4297a5522b5213fc041006d09f68c18b4484db172c4b58668848b07b41e94223825e0032110c3370445076637680410dfe18d438c8c29059a24dc26f41b98d221bfc2d386350ae5064e1bc8936831f194c23e417b9b8636e20bac6910dfe18d41d49211259a118c23382e126264fa20b2c5a71ffe0ef4250409b8752091c04d824e827309148994125827204943038b90824b04942ff8138824b2e3c34b813902ca180c0928b8c82cb1adc42690b30295057635f8f02827304e40a9c0b31ee2003209ccb910c02054c5c886bb109a04e45c68125103d054e2fe8b65171a297c5c785a3001a0f2409a817282970bcc09cc135001904960ff8a5e808f15d46ee8513008e15d42ad850f0ad5011e2878308807f00fc0238d6c823f28ac08ec1ff1381046e22d86cc82330bac34641179ee227ea07dcb39152647e457440eb9bb63fbc11f8fa481cf3fec7dd823f1bfd01a607385a70e1601a4348855f0db603ac13f90d701f617341eb80a881d701a428484c90e16169c9f1855f29860464075857901c1043624885d3124103ae07382d705aa01a4348847e81cf01a428484c90e16169c9f186910abe1b6ca61943d01ce144c2bc88671c65039e03486910abe1c2c36d85a701ce180c18584c90b9a11a428493e30c321c2c22184f728c5039e034870b0a121a442af86db0b96356c1408055274d02de5b5948717f902860c380a080df006c017929b1f4101a62d386910e1617e430180690b9a047c03786b1061202dca1292cd26260f8ca1e893b28fe19643468939031d02de30186010bf201bc1848b71032201a42d3896f0b9a1a4432a80b71bce386c828928b008218648b380e727ba2e5a073c70b07360c3470240b78b4e01a432a86390c6e180c45e870b0bf201bc1848b710d62173408f94c30d2202dca3f84470cb21a341de80e1031e01049d4830d073d02de2d385cd29863ffc1df8a6480df169c03485cd0bf2047c45e86010c061a44037822d067e0df406b80eb0c324b347ff93130ca6096410380e7016e144c04440e78c6e17e43488de7299e02f205bc37d1c5e2412037c5a700d217342fc811f0d2201bc3299425259a02dc0758ddf0b3902de348855b01ae4f84073907d253639ca037c70b0ede169c38593e300d21734300806f01ba144c1a18e051ffe21ac223406f8b4e01a42e6870b0bf2047c45e94c3070a03ac9668fff0c6e0b2c0d640698b9601bc03486910b5623ac02082730b2a01bc03485cb0b5623ac02085a70c06361445e8601074a17e473280131c6a02dc32a810d05a64b3473080dd09720a5c2898453068e3d7205bc69100de01a42e585ab11d6010413985a70c06361445e8601074a1c2c73293e3002617e471a828b12d6015c7d085130762114c05b928b25c20c7c18892f91eba259205bc0c9070a0aec1a1897b1df501be2e586010c0617e4348830901ae4f842d5907f045a01040c680b70a2606e403741158d6244ba089d46b146208045284111a0762aa40fc8afc81b305c406c400b8e1e002a083caf703a628d2073c69111f502ee26b8a3a815b0ddc0a88b2480db087400040378abe1c1a019cdff047a3fea012c9191bfd003600680ad187d00360198bed004a00345dc85fd188201b401b8a8f06ee07fc01286a512ea1c645bd8357226616fc8598e0f0f8e) (ReplayFast.packedGroup 6 0x1e9c1688b1f05ba0874536830484d306342fc8bfb0d2e1acc56886b7047221340fc90b322662d8a12fc11d0c0606361bc819e823b06340e2825f170e17fc5c48697023a04aa12fc2df033e423454685ff03fe0c9461c425da11a2b8a0cfd08d186d06363018069121104ce105816082571adc42690b32266047e8468b78823b07fc52e411ba11a2a3205ec11b017a317a08dd08d187902f63008c59017a30f2067c60f08ed02f605e8d97153e181c5ff83c9028204c428c8a20817b30f409a8d9718be507c0a48f050d6e1b1c22e884c816310c412e825f1f5102be966852f0db5024e0ea800c811f1264294408d892e02f202fc08f1456024c0468a2700be28342a8819d01531874661405f80be024e08f808f811a033a02fc1df011e272c0d591330f421e6c40c880700be1104a3a80431b621704515405f943e017c0498a1680bf017c1a089f4812702345138133145d023e0468a2700be27d438688b106a620cc44d8a1f145e285c0ce91330f36201c099408d80be27d40348a2b011a132404781ab033a44cc3d088190f1a02444e5812b142e287c22981ca8123187c6d8804327b618cc12382691289023e034811e811b01a45158a0d0c3a06ac0ce81ff22661e8440c8f81008617fc1cb811680bf077c02f808f269628340468a2b0c3a0474661408f811e28bc31a8093033a0b7c02f8a1f030e024415c87af0699024e1ab92d306b1024637f8387226a06e2047c19d00be287c1ad818708a633a2046c3870119017e02f8755145d017e0ef89c106b60b7c66089cb00be28341c3812b0371017e1c3805f0c3a28ac046c0690371017e02f8555142d017e360811a8013017c42686bb0011017e3d880910ec2017a004c08d011e002404980a9015e0032054c0a9130e24cc0ea88a2812714640cf40919ba22442047c0930122023c4934091811e011c092819f011e002448581d50161023e0c68091011e09ac02382af001909ae0498091011e0abc4c1418d83a60024048808f0319024e00480930122023c13542af89da3742049c1d300120244047809304d7242c0c6cdd10f6e1d94396892e8127067c04985110249024e0488093069e1edc3b287b32116024404781cd0e5a0634034800c831b067c0c689970a3a22aa0c6d383011a233a058c519112902560e0895080130024046c511033d017e04880b080130254048800900be02344c6897f2542203c3b380b1811e1cb2046c519011a02a4057c1cf114102a609a8dea811b1464451896d0262245496b8dd080bf00244cf89870a32003445381311bd50026046819f0c0e088430087090d1e1afc2fe86bd123e386c00484410436017c0548653210a015c1ef40a98f12369c05486870036243202fc095011e024c7428e8d1bae194c7508e7c80130244047800900be02bc0588e5f0d0e44c429c86130caa0e52058d463059e27b415740af811e024c741405f92020e2405740098122023c04980091d0627647c240099bae002406d836f17b6518a004cdd70122023c058936700be2f6c0c689dd28c6397c00493e281630244047945d210e138c00e818d0162397a110c6bf1c09067e4bf8091011e1cb43af911b1ba2248a046c091011e107404689231ba21edc3b2872d12fd0236046819f0442224c4764221811a146404780931ba21ed43c6826b039e1804455419f839e146444a8dd10f66422c8fc888e811b154c048808f011a067c1108762811b1a84046812d026a2284472833b06a61612110c80121164284177867509d223dc11088e4883b0244047899f083a23a4110891311fa258c2ac8dc10a32229a20ec41d0122024c76a8124883b07e4467441b82020b841c4d0c707290db61b687e4841f1f140ce42098412083a18fc7cd086909ee5528282845745ac1454209806216d41298208844b195c6dd84051c01027604e843e8413185442e861883d329c40e98aa28373389c71241759fea0e24802415182ea054400241a38042106a0a8c6ed0eaa3984a08400582ea530c00293e90eaa169ca1182e104de0592086c4f9066500160a894c302ea180c1d481e901fa040c08080e30bf21bfc355869105ea4ccc12785a716e21d540dc863504f64f0c186831f0b8618040008259021a08e44308db5052a0b143ca91210eea08941158005004a24f403d410d85ea08240868de31f123fd47a68ffb0346174c0b4841c821b24fc11e82911b5624ac6fb8dff01220432104c93f139a21846da808f052a08f4495810d1bed05462fc86ed0c060fec52985a902a2194c30941518dfe530c2fc86030dda0fec018801f053216a42e6820902a224dc170441b953a1c4c54a417585a208b40ba44178d9a418c3d282df05e6298c0fc8ac28317168c0c540c58192032c06282d709820b82157c2af0cc1104e65b86da881f07844b4440b95ee073c00543f787be015c14543f1825a274a1f7c2d304150fb62aa81ff0c3a0f2c2d943dd8b5a1784828861283c70a2c02781e287a7189430a43cd9b5245321dfc7c502490ed64a580e10dea0a9c3304021804235f411f823d1d9d04de11f8136876308fc7da43ad8b3237ea133c6551bb20a9c13343ab90ee0fea1d2c6bf26c50e7e413941486e317a46cc42cb8b4619b20cec1df035618044f28607033a045a0f4c6ed02a207a20efc9e7211a278a0cec9e30792155c09a814183fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2c621880b104b63a220c7c30b016e063a185c2ad031d0c1e846924c8503042421f426ba1061aea0c7c26b031d093e57b814a840f42541fb418f90b2081c1278ddd0c9e1a9c0c78784849f081c42c82490c761a9c38183270409081e2f88858840b1c0c37a8789129d063e2c086a90c6a3cda057c35b00820d8204dc1b3084900160c780af0b96180c05b806901360ea4127826f04a20b84946800506f5026e04d94c3031e180405b80af040a081c0f986030bf201a4140804308be44cc3d0879b0f461f743d3882103a62ea45d98a7117ba12cc0e782b713ea2c6c1ce856326ee138497183e506e60f142034281816e026c05782050b8e081c0f986bb109a42cc3488f6122660bb416d897703a62c0a04dc601016e02bc2e381f30bf201a4092814b0f361e9488d885701361aec16f804317a231949c4869b1e36091c1e9418f8502063c31c88da850302bc2e58691050209bc13b80cf259a0b340adc65b02b50b362318660819f194c0674281815e171c34886152466195451f846b050d063e05785cb0b8e1b6483e8281031e185213ec27d03d1064e09a8372815f064c0578691008226c49f486550cba385c9664193815e180c34893e908e611a41858a3f2599031e37f8e5b03261982057c0410bf2031c2d58b7f0c0601a40a880b7002618040dc81591e4e1ac419580430d22169c9f486db08b20f041838e35059a158416d8f390b0615fc2978563015e24dc9198625048e0d6452b80210c961d141ad83ad83a604921acc1e90c96008434d90a70e8a21bc9bd87ff0a0e2e02195c6030da6194432e828b14e64fa2166c8ff0ac1031e30080b7067e031a13ec04304fa08740e98b1a818f01a42fc8603059a4fa406394e512c226c2166d333065608d46d68c5d2789031e3018069002618042fc93e9000209f41668001008608740638b23165e12cc1d642cd802601a430080b703d10a8689986e4816f02dc166835300d21a442b092ba816f0b4c1508945016e4c04053860f0cd2172c23b40b7816e39741ac836d25f10d6616982a10c6e2512150c2d30e1a194c1ac82a11f0e4b32150c2a11c090d66329870d06a61a4423192cc8543194c05b82cd0d224be418b830d13024b3205bc0b725f109b608d8a9c816f1c3434883530db602dc74d860307ae01a496690c71b9502de1a98691257602dc1eb860104da431c15d40b78c0238141a1817f0c0618047028343016e0f3c2fc860f0ca64ccc03482cd0d220a8448184fb09350a86169838704b20ce46c6806502ee03cc14892f9060235e40d286b90bde0d6205bd2f906ae180c2db83d70542180416683530d22169c95d90c704da17340f98f61016d0f3e1eb82d306a61bec14383cf1f2e431c97c43cf85a61a441a982870e1a1b6c2359232859b180c386869106a61b6c97c82cd0c360f5c72e83cf0df638142ed8207040a171c06484e124660e1422288d4879f0f3c386869106a61b6c1698772879f1a4497c83cf061a234a1e7c3cf09b60f5c97c91310e1a1a441a986db059a381c3078542879f1c34348835300d2186c74d928d1c0a3a6c386869106a61b6c97c82cd07ae39742d38bb5259a0e141e78531040e23521ebc7551cba0d14034869120e6179c2b043cf8cd21ba49f443bd8e1a0d4c34881610cd21b6c23993e8872708041c9437394d20dcc5dd8601079e2c4c534837317760ef45de833f1b3e01b21e7c3cf14d20dcc0a88bba879f0f3c5df83d715920ef45de8b5314d242e454c884c87af0f3c5df8bc107ae07cc7358b5287af10dc0068bc107ae15945db83cf177e24c4296816087af0f3c5df8bc1077a2ef453490b9043242f44268625216624945a98b09226607cc44293e9259a2dc400983d712910f3e534860117760dce0ff8497086e0dcc1e744978d762134859913316a510de5348511177e12c458980691776128421b8496896314445df806917760ef42738bbc894301a45dd8ac9040212845df83bd177a29a46d8882f0f4a0bcc28e82fe89432eec564861f077a2ef453a8a68892f2f04a468b52877b17e45dd8b530bfa2efc35d884d216644cc0ff8a6886e7073c00642c78b122674a4142ada8220ef431a83a90dfe1aa4127815128820ab41a082c686930dcc3208da483bf0d240ef44598d221162004c009248911fe0049224861300241844467801218c2144c009051111560048cc4804f002401340858012021201ac0090069113e0048d3e81870024061444d801251ca223c0092315074600481d0887f0024483443d80123c8a21dc009130910e60048e468853002473f442580124362211c0090e7d10760048714876b00243a44397801247121c4c00922c50de6004882286df00248884015801200521acc00921e90d3e00490ee8677095c30441bf837e39ac55e432580d21822182d22b0249079e0f38ddc855f0abc0e781cd17850abe4f781d314350636376818c84bf1afc317418d8d4224dc26f89370dfa1a8434780cb0c820ed46ec82ad00823754143418b92c2078a08ec0bd023a097c0e2860718ae181c135850f01664d4c2ff80430c6a1bfc70a86ed049e30a40c582e112b60632135d353018a0d120c6cd610319062e4c7893715e6062c54e426990323e0454e425f8c061fac5fe418d80862a7419f806d16810476359811d031a097c2fc8bfb0d2e09a411c90b91096) (q (ReplayFast.packedGroup 6 0x178c6d982f5070e1a4433f868f034a05343a7906b0ed61cbc0eb807d0b1a0ff4169851f0a7a0444773926e8047025c00485cf05721a4433d868f00460b3c16b820b222a0d142ff86550cbe045c1c783430a26055c79883f901c201ac0af853d043e011408886910d1e14f4856884d255e42cc3ff88090225057e9138cc919e633fc6758487036d044e348811315ee29041988691153647e45784157812e0e3c01b86910416002434791470b6217a400e803107be08946e6853d022604441b18045158207e45304117801217fc01b865f0caa025c16b9115068a1a44011820b0cf619e43478cf11a6614f408890ad109a42cc08b85f71a6216c42018c7e822f025c348802304161a3c678853d043e13d469a85090b1e093a081c97b008a1d6204bc0970046040a083c23b0001040e46e868f067e1a441058cf10a7a28d40898359264204441ae8d2c812f237433c867f0d1e025c15382a5225d025e011887d27aa4f24a9180970a26040c348820b22c2041c64b817d033232c2083c5130d22041a081c6910416041c67840978d22082c36a868f068e541443f8a35012e002a07ac16918fd002600486910d1e10b430440f18a7a32c2035c6d70d1e055c0af8343110d00260c280090d1e008c36a8691041621fca828347001628d40358103012f05a40ea8ccf08ae2bda035c67b279e0b62004c67b05ae0024a6a834480131a3c0c286910046082c004805f0a7a31dc0b58fe28013008c08b868f0d22082c15c82710892002463b8ceb244e33c403086550c1203c41c78cff07fa33cc14f81a68013008c08b818503961a4408890fb030a0bd408b8009012e00043ce806a812f008c34882f5022e19e433f868f071e0ccc0af806b0cbe182427c850f1a220dac689406b80461a44005869504e20e1c11d809704320dfc0da829d1aca1ddc3df806b06d1025e11d803b053e3ef43bd90e70fb61ca436a86910d1e197c304809707fa243c70f946f07ea3532004c691004609c4224868f18f231fc032838f0cbe19543048c81191232341fe80f50ba20a7400441a7834e00220e5c68f0d22082c1a18c7f19e2000429e8113001608ec0228baf152107162468502831734cc2018d30830b1a44347813d8a2e182208bc023022e4cbc1528691046a08c400e802d0262145c09e818518ee31fc0058319024e31ca0c2c517004606141ac86bb109a42cc32a818b037f1a4418c832309f233c469b8d2d1a6a1b7c088418b8d221a3c0ef816902d632ba0c2c0230d221a3c29e805f02d632c2098c6910d1e182208bc6eb01fe0074043851720f102a680280370ee2400c1ff8401200e41646f94037806e14440c24037837e00dc1268116806f00dc0548bfb17e204c40e58b68815306143008037015206fc60181d3174d02a614b81850bfa0b8c0c280370a9e300c5f888bb04262b5c4898be4806f0b8c05483cf16da062c5d582bd052e0f0c0f7861d17d201040c280371609062e15e829701520f3c1e1818b104a18740e2854f106e20647c082e283170614489811d17ea04d40e58b6c815306141e18221030a180414b818b078a07cc0e28b4f047202a45ce423983160f145a781f3030a180414b85a30d3636a4899879b129a13544868ba109ae2e7a0c5c2e3030a173c1e183d1074a062c13f823917450e960c28601052e0f441e181c50b9e153c0c587d91739062e0c286011e920d4c16986fb03164ccc1d243d1830a180414b83c3038a1a3c2a782e303fe0f4420c80410c3a00dc06b8b5f29ba2f821e8c387030a14644eb8116878b0f1402083c2878b061430082970b461a6c0e281850c020a5c0f9854f1ece187476f83d107a62f7c5f08185078a14740e6811687a7156c0e98be287a30614382868f006e186c3de83c529ba2d821e2c4d7047204d4179879b129a049211cc185039e08e21e1c2e3030a18040c281c50a9e0a5c10581ff05962b3c77a86bf1da604c411c42bd8c020612126c519030908e628c8116842f42cc16d920e838b1b2c0c28601052e07141718f8103fe20bc3d282f31452147445441c5830a180414b82df05c61b2c7c081ff26dd06fe2fe8185849a0a5c0c28045049a06141e281bf038a1aec427854f042e20d411c82970c3a215c1e884c9057a2b1c22d83c287a32e7422d8b5e857b0614385832504ae18cc9ed93e702c108e614b81850d7621342a7823908ba003211cc1d3030a0f445a74217830a0a5ca648238838b09340c2854f052e1aec426845d144506fe12681c5057a06fc2b68185049a0a5c10b8eef05c506fe0c2824d038a0a5c1e286bb109a42cc4d081be87a3523411c43c5a5ce0a5a126c24d030a1aec42690b305c64ec42a58184849b0614002908d159d06160c28ad9000a0f140e28c13049a30145b58bfd11e22fca0c2cb6b07a22c8c0c2825b00d230141e283d317f90f461e28bfd07a201a40a88c0518260b8c0fc93b1030e02fe3cd92c7017e3b521e8c3c517fa0a5c30f820107a10f4e3238c12878b0f4c0348c050aa60f1456c82e303f22dac66186210b822f9a1e9c3c515b20a5c2a788bb17e50f1600283c517ce2dac16f854f052e1874a448bf2878b0f141e7c25b03890f164ac83a9a5b214b21b0c00d281204921acc8bd031e0d6400681d306e50d6645e80b31ee10cae3f0849c864f07cc0a5430b8c9217ca12dc0050559) (ReplayFast.packedGroup 6 0x194c01b84010d221a3c2648c2b02de06a407684d1028605a40a38d51029a0a54249817d061232fc67b81991f2e32920a3c691007a062c249848b1aae051c3fc8d14831706a414481a7052a0a3c68a818b1a35069e0d480ed0b1a018434781a682df06a4076858d00c200243478d230ca613f46958ccd092605a40df83970eda05bc192859b0b9e119a0dfc0091a56529c14d8d031a2e062e2f4933281fb01f401b8157006a01ac07a817100121a4433c868f0cfa0c4428f84fd02c605f4076818b185627b491080fd02c2194c7c781bf1a56340c6668cb50926529c084809a837f1a447c782fb047a32cc0cc8c9a831701ac03e868f0a3e05f40b1867d0cf20c4427e8157006a03d400480ed0352062c6578cb50ca6331c14a8493061210a421e8cb105ea0dc4659418b81ea06a403e868f0a3e058c035867d0cf20c4427e8157006a018400481bf100a1ca4890874b1d623334329818b19b506fe035807d0cfa19e4347831109fa055c0048691037e333411e86090bd2332a0dfc07d0d1e147c0b1806b0cfa19e4188815700121b540848eb50e9e06640df8c9d08f608f40a38c9a837f055c07680f500fa00d400486910d1e11940df8d250ca6182424585e90136529c68141bf81ea06a40ab80ed00fa0184348868f047a06fca5f8158837f1a448b3840f1a02343c245879282e3002434886790d1e19f4690817109920c4428f84fd02c605f46688cbd1d6a41ac39781990642445c6518cf5081e342a0b8c6790d1e19f40b883110a3e48840be80fd296232f20b8c58d02e206fc249848b1a923ae46a141bf8b1a05c40df86531a9106fe27e8cd102d216340d480091a4203bc030868f052a069e1bc876902de0e1c9ee41718352002469080ef00c23504329848f1a92009c14a874f076a205c0b88cd1029a05a40be8eb1197905c60d486910d1e05dc2b786df1a7245a418a87ef197903d603e803700d6055c01a86910cf21a3c33e80f519b213f418881a71a9d03d60a180091a521a4434780f5047a182468985e9103503d60b481a5001234a43298d5d052a03bc01b868f02e2351c01e8401089e03d46a7848d070e35541f181470b9e344c90c923082e3002469482950d220f64230846f1aaa0714655407d884e00d2035c035084e01ac0ab80350d2200dc03e84c907b234bc20084fd1a6101f601b86d50d221b5c367868f0a3e05c427e84131a62100469783d9033201f207ac0ef1b7901ae01a81571a6a00246678d1d0366194c69b8295092603d403080091a3a03bc1bc8729072e41ac36a86d70d9e0c84758843d19e2104c0358000834f100426483d91a8d055e0ab8c8b006a12ac348868f10360f942088037034e13241ec8c830d921aec3a08408834f1044639868f0a3e31fc0b181b300c6002463e817d18de3ac43a78653191a062e249802682af322c01a868f195a13f40ab84270a3d055e642848f00ce002463e86910d1e133426483d9190606a41d18653191a009c042d10f113e0fca01ac03518fe00d40d38c7309fa32140338c89191612140c2868f02ee0214641871b221e0d0c18a831903be3202042c035034e31cc0bb86d50d9e1a3c21081d4806b069c00486cf0cc21a443478061296a06fc0ab81d7010a0ff4201840503960f6450580b50892062c6a78d230a3e44a4242858d1a7600d425d4085806e105401b8009084202146988d2f1a3a0e8c01e82a3047e08f467891d100010216004868f06860c5418c81ef1a8234846a38d391a16120c14981b5047a02120f7c009007a07bc6a78d231a76343424281b5052608f422341ef807a018400484830e360e8c88782a303c2077c694823d1a2507860048d09047a347a0efc009036a10e41b782931a05075e00494b50d1e356469984fd1a9a123c0eb803708420d0c6a28315063248e469e8d11221e10e20ebc6d50d9e1a3c1fe81d58b3e147a0abc0090d9e19840d381bf0a2e13f40bb8156839713f40db41bf8cf219f466b8797103600dc05a840519a100d63f98293006906de6a08d450806320a041c0091a4e31f40418d24834f050c00486cf0cc21a4433c868f0cfa1e5c40d85e10c11061600494b501ee31f20b7c1a903ad057e09a8b3682b305640af8c77047a33aa0afc23f07d505660048c7d19de08ec681409780121a4436b81e1012d055e0c58036829b1a3c28f85971035045e69580091a42348c67782c11a05039600480ef01ca3272039c0731906012463b409791c2082a02ec05d00121a4436b820b04f24a4c1f0846f045501f6697846f193d01ce01e803b19e901ae02c816e804742345094009801219ec035802309fa1954798402380d6008c04b80090cf219fc197838f292101ae035807d00e6058c0b58169027632ba039c16300e631cc09d81268227058c348816b02d232bc1e68cc881eb03d4667407d8046025c348831900fa0fbc678407d8046025c00485e31b6607cc16981be80d7008c10a809705721a44347806b02b201f408b406b8046025c348806b029a055c0898c7e82af1b54348868f250210b416989610a7a28f4138414d8046085404b82b90d1e045c19a851719e2415c63f406b812e008c10a82b90d1e01c40358117066a06048a88cf0822f017c0d5877f0d7501ae01180970d2201ac6678113866a01f6169800a80d703b401d80090bd2206c2b18023012e))) (q (ReplayFast.packedGroup 6 0x178469783e309ea11d469a858f07b50066699803700320ffc697401980221b54348805107b20f7c1d7896108f1005e32986d50d9e005c69884f50b3d005e0048011085a00dc68e8d3301ee163436a869100ce120c1ff8d2f076601441ef84491dae0ebc25d84790fe635a422a8d2c80230064287801900121b3c03d80230072070400b803100121b5431284a700d61bc415a865323c2183c1c293a905ea0e1c0088c7f1a3a00047118d18802300d400c851705ea00e400b8009062a041438880110076349c6918d2119be00f46664011802e00d43488c8518e632246418c7500fa00446d4914d024d00ee00b8031006a00ec6868d0b1a22332c66e803d82d2004201dc01907fa08f406a8113035500e601d80310cfe1a3c01c811500b900e6004803b1a3e00c46848291190203bc0f0801907fa1a441c382c90f2a4484878902d010200e46798163079a32ea01dc03d0496194c01d403d8cf200c4011867f021a1b5c00486cf0736018201dc00905c1005e01180170132006401d84cf099a1314047888d06ee0d242eb403b802e008c00c80090a1e0b844464017810600ec00c80950062005c0ac807307fa0024a5a807f0e661fec01e86cf0cc2189412c803102b20064011856309f2145c0d58057022500ee00c8095002e01cc01881590106008c04c803507fa002426784c5011e194c146803b1b0e09649b68116807700c40ac803500320ff400480e500760edc6918cf7010a329200bc01923d2008c0dd842722ce008c00486cf0cc2041400b40958842006201dc03102b200641fe80091a4a343c67c8ca7052200ec042c26326d9020e01181bb013200d400c83fd0cf632146438489074e184c0d680e3099e3224087844b0842320a03ec0230ac6002436b8c770506015a03dc4270cc10186348868f020500c600c8427006a00641fe80230ac6002434886d70d9e19842ff91d10c4a4e5c6bb933305060074018805718ee33ec6778cf7263233b4678806109060a3c18c8313199233cc0d887930846443c22483e10e3633d202bc6910d1e14f41ac805680d71bc415a809480bb0cfc69640578432044201ec01907fa002401e8d21189a342a01ec009296a00641fe8083189a343c4638d108033006463f801900461a3c01a8c85006e00f464183ff1912165c27c8c730ca63234248800918fa0a5428f816302fa0a04637403d8032008c01e84f918e500f6098869107b2006401a8c8500ae00f48d08c6d0892019c0048c7d0046158c34886d70d1e31dc14581590fbe14f439a83590bc6044464690bd0922115202bc5cf0d220f640048c7d0d9e11bc02b87110cc232241ef8c870bc60614240827918f231dc0d281d0807b1a441ec844900324684636800918fa31dc2b482950c66323201ac4f50045006601184f5006e008c2b186910d1e006401a8405080230ac6a68597016609ac1ed4035806e1a441ec802300121a3c0db8d211a82165c329851f1a9213e40b182950922334421f8d2f021205f465e4019806e008c00486d50d221a3c2248019006a017420284011a9a348c2cb86530a3e354427c829519a600f467b823f0ad232942328d4b091a0d3a01ec0090802348c2028d4d0ca6354414a81630996008c348803d047a01ac6d48d0d011e35d42078dee807b00242008d2301de00f4348807b0e621e6493282c480d70024691823d00d6343202ec0370d221b5400c802300121a3c0db8d211a82165c26580ef0ca6147c6a484f902c60a542488cd12816338c047805d047e08f467a8d0b00d70aac04b405d99a2002469086531a920a5402e834f19e901760048d210ca6352414a816301de008c02e8ca300aa495c12c82c51cd21e5465e91211111017622486d50d221b3c04f81c308f609644468537041a1be201ac44900460024348868f006a348c035859708de147c652816300ba070c12c8263042233da02ec0091a4608fc02e8cf680d7002469186910daa008c367868f0cc23534035851f09f2058c669807d08f2352c02b848107be00c48e78d0d034a10f203ec69100f901ae348806b1a9601f61d78711094a08a2035c0230b1a35340048d2301de1a44505844900c2158c217848120ba14143fb87f50fe60e843a787e308aa10cc69d8521038240f427c8f1f19ca334c2c891fc806b1a4401b8023080600d4264806b0a0a354c1d08489010a33ec03e816909f2335a042c69104f101f60048d2708920c8418f872880d71a441d78711094a12b201ac691006e100c224802300121a3c28f84f902c600d46938cd700d6354c1d78711212a32a409b8cfa80d700dc20180091a4e1b3c33081630d22282c21784890262178c0358d11034210f2035c023094e1b5433e863b05fa162a01ac4cb00461a3c34886d5003219ec33c8653006a092c2c382b1192500d6329846f01ca118401184990d1e147c0b184f9006e100c3488a0b0ac600d42c58b5d028a036c0d0806b00fa02cc00486910dae1a3c02e828b03e202ac29e8af72176044203ec3a709121a443478085149901ae0048d251aae335467382950922502a01ac4610d22282c36a867d05f9008e03e8691004601ac33e86790d1e00d41ec84c906221184a3a904e804700d4035807d01ea055c0b880fd006e1004348868f099230ac0b7865301da368c348868f006e30ac200814719a605dc3eb802281db) (q (ReplayFast.packedGroup 6 0xc1c35a884d2166054c01d908d00ad00ee008803b009a02e400b85f9060e1ad42d380bb007e00442fc804d27d221ac6f386b3007602e400b803700d20c1c35a884b20722134404800d1b8a20fc31283ff080a373c966916522ce10bc0278d6f032e387201fc0110bf201349f4886b1bce1acc01d80b9002e07cc01b8069060e1ad442a8821109640e442688090ffe42cc059803f0fce189400680fb1b9e4b349119165085e013c28f816300ae20fc70e85650c5212ac25a940b0d7213e4180405786b20192026c037002201a42fc8359060e1ad442a8821109640e442688090ffe42cc1e0804d002e1f9c006805d00ae07e403080659f5a2cf2030c011006e01a42d385f9060e1ad442a88210782013442687ff002e1f9c0068809109640e402e805703f228ec33a8f0880af0d6455a88e300ae2bb202ec0170fce0d649d588c3149e015e02e82f8809b00442e0803a807f0d6400b87e7001a371401f93ab03f22bb201fc3590fce00346e28bd68077004400987710022004ca61800502ca002400880130b4e001403784db0076079408c403b8d6600440348013000a00ec27f851f22ca013c251818100221acc00980050076169c19f870d007e4f8c988403f8022004c002806913da4c4201dc01100d21acc28f85210022509432a86530bf2004c002886b1bce1acc7d784a31b3e00dc27f84f70076338402780111b3e000403285f900260d64002886b1bce128ca128653006e22d432a8faf01d2021c20d93490152182c0c98175007e40741ff9012807f06d42478cfd018500ee0b1862f0672363433783010d720cfc0798291007e042404d83871b7e3782008c045002100d631a88d0802300d40088056806b00ec022818f009a2134859891d288e00d202ec5470aca50046e2883f073a0d9c911844d0fd2065470e852709b210d2026d0ad128500ee022818f00ba1a6401d90b51ebe0cac727887a8077158c02e869900760114026818f0d6a213485982f913ee0cac308887a80bb011402bcb3702be511a01dc0450a2600ec02b8b3702be507a02bc18f008a144c3ad86950076005c2b286b305f21ad410c884d0c4a2024013842f25221822026c16103e6063c022804d1ec22d1a026c16103e60114856884d216619dc7d68b36807701145a18eab001900d68508b3680631aec426880902a6009e43d81951c39008e3178036802f005c0348023004e013462b4027802e00c401180270a3a2a72013c02703fe00d40188023002e146c7158c3b09ca00da01ac031002e00d428e8023002e2bcc30f803a806b00240118017004e00d462b861d184201040d7404d8a3a00c60188023002e144402f403d879200da011c35900461aec05e819b023d008e35d884d2166008c1b9940916a900ee0348c56806b01a400b4031804e008c01881cd179100c600b858d02920d6405e86c1215a501c426803108ba2de2018c017211a01a461b40278a22005e01182af0a32008c01380171791009e0e98c55004e02f412d8635006a1aec9698125109a0d5c85987b1073d009e0e98c5502921adc0e9819b0249008e0188023004e063c05e86950256046c0fc825c8063008c013818f017a1a5409581f3077a00c40ff811a8063008c0cf80268047146409d8023066e1a9430086070bfa00dc0918031025a00e46c1807915362a344398a5c807325845cb4031943a06744398a0e804f2a740048027016e315c0118b8b00620d4c169831b00be04b416f8c3b07da06bc610403198aa00c40e7805e8063009c2b68022804f263c0118b8b0062315c0a8806923ae315405e802715e6169c54e81f92762330c3d0879b044e44fc81c86030436379c0e7805f00720ae416782d7048208540aa8451121e2c940d684a88073169c034870d287a00e41ab836d0dce18943c44039866a0e52018c02700862bcc30f8201226609a43d0402795e6008c5c5802700d2315c10091330f4220643c6806918ae1abc5798c1f153a00c41ee40279716475c2fc839918ad008e013802300722d0462b8e2b18760b7401e8af3007600dc08e86c1078e11746108831098a17fc74d8a9d0afa010a01ec1350c3e080417887a500763f9c08e403b87922fba01cc027006b01140cf403189920242013c027004601a48eb80b715e62d0461d825b017a180c34e8037026a2d0416e8a9d21422fbc0fc87a10f4644fc41588030bf213a4021880b0ce2090c20085d8804f02dc01185df1ec209740fc826c8047144428c8607006e009c59f800d05ba2fbc1e48022804f073c3038037141e275416e8bef0792180450e40238c02314200cc1fb279500460088017a11a0dca008c35905ea0be4022887b00220d7434c86b706fe42f442588570f4e1f2c1c5829509260d740d480f30c5a1f0c41e83b508760194181401186ba0bd435985cf00220b0c15c870b06fe18947248660802301140e986990d6e215c3e5884b0f4e0d741bf8627217a264c1c581cd038e009c3a78aa1043a4d5c18182e51d5d00260088009020210ac008808b12c2021c026817f0dae1b5436794af0825002600b80090d9e198200bc0190022005c0bf8031002e004400486910dae1a3c0f690710516114c01180f08063005c008801902fe004436a81ed10d20582011c01102f204ea00bc017003310b40084017802e1b5434880370ca634cc00c8d31016a) (ReplayFast.packedGroup 6 0xb4c1a980991cba1c3404a84cf0bfe048412986610c1a4ccc010810506a60294448839b062e0c340418560812b03e40f1402185a60d4c04c80b7008e025418d80e9027600846b181e28043041413b8021022600441e5800882430b4c38684cf0cc202dc98080a7019e0f541dd411f80e600ec323801481770d6c0c380ba800f001ca4b405f800e017a023c007008d047600388508237001c13e4119800e219208bc00703d1045600387528227001c0d14111800e105a087c007037104360038a668217001c20f4043800e010a081c0070a79040600385f481fb001c42f40fb800e38aa07bc007125903d600388d681e3001c25740e9800e114a072c0070e89038e00393ae81a3001c5ad40c7800e306a061c007165d02f60038ade8147001c5d9409d800e309a039c007167501ae0038aa280cb001c556405d800e2baa02dc00715f1014e0038acc80a3001c580404d800e2f72025c007186500ee0038c4e8063001c5ba402f800e2b0a015c007161d00560038b808027001c5314011800e2a22007c0071485002654a80078026002435d884d21660044003816103e60bcc28b891c800f003c02089350012001c48e86bb109a1ffc1ac804100120ea403f8017213e00340e78a1280270014007c013001e00540fc802b001224748f7402b801e001e00380c2802b003c0048b0a80231acc0038608801f004c00881f90b4e096c034800f0d76213485982ed029619d42e0801714760a82007c1612986059400980110b4e003c35d806b042e2132008c01102c207cc07140118022063c42d86bb109e180c01b80690892002405988350e3a188c05986bb10a61f7442690b3000e004c0a9908d02522ba44718aed157e0e3403281c91cd607f41b281f5002a0e241f384b500ee1022008c0690ccd001e00385f90021001e2fc802b026600ac00385f927b618cca3a870b005e0132015c00700560b9c013c25727b618cc38593cd2269001e01d80070b5a53543198031004e02b406340278bf21aec42690b30f6200ac01d93db048e18cc0518017009651d421782db10120bbc004802680973d140924031807618cc051801700560ba41739475013a10bc9ed82db0d161aec4259039109a42cc35785f90026082c12780731bae4f34969804b0d261b443698030809700249078afc8063004c004805d0096014402d80308097002423e8053009600c60188020809b058413c826f0552198201dc02b05b61aec42690b31f160582017c09504ea0582015c02b0b5a01ac00b86af009a135435d85f906b2212c81c884d101242cc004875b02420d82015c02b04ae00ac2d685f900d61abc02684d5005e00ec022c55f0e161324221403b8d76213485986b3017900be2d6801706b21aec2fc800914761d6a015c02b0b5a01ac00b83590d5e013426a86bb109640e44268809216617e4004875b02c20484193402b8b5a01ac357804d0056058498994750e163e1c9db401b805a006c01780d0802700243bc860301ca03a473581f300761a542ea80ab215a215c846845b06e62324009804527d2019445f835724dd03a61ac872481cb423452d40d78ac6103400b4045808a1aec42690b300d20d82022c0090ef1003e301803a8013035c35d884d008a07cc8598009296e003a022c00902c1003e8998b6e8013039402080e50b6e003c35d884d03e619cc1e080e90d66011413b826f0c12033ca3a815b0011011607485b70d663252007c0f101d203942db86b3067603a401b80450d7621343ff85b70d661824a3a8441002e4ae41b981d3001d03c607480e50b6e1acc1a98669013203be23588f281db251437781ac81d3145c1ac80450d76212c81c884d2166039426280e901da042c1698945002e1894077881f077e07fc6e28e0c81df0d6435d884b20721acc3d58dc501dd03b61ac80450d6603b417f87ab01de01941ad881481df04d400740ed8d76213485987c5024a083ca0f81cd06e503a607280b98abe01ec05c822c80cb1aec425903906fe42dc770862500c9039697385b70d76213485980e328f250247f640e38d7621348599133103e04d455f40db8a76005a06bc6bb109a1ffc85982bf0aae1f4a061c6b3027902f60078af71cf100462ff801080cb08bc00b405faa260c12023cc47026a155c05e80470a260192023c0470186017a023c0470a2e00dc6308b9509b62b84623940901821e8c1e08c2b104223ba023cc61172a011c634801711e2311a06ac0410ac2013a023c0d50e02011c00b80d71729035606a878681af311c35482ea81ab035435487550682023a06ac9a30c6a226c97c83750c12025c18e4065945604b462380d50ab62e543e2879b0f46446c3b293e1039a060c5ea92a50e5a01941308afa81ab28ac00b8b951f06311a061c1cf18c102f67948b94817704d467440b98abe019205ac041009d02ae097951480130024166408d80120232054c00904f5027e004849a81370024119409980124aea04bc0091335025600480d681230024465408f801238ea043c00920e50216004861a810700244c540818012235203fc009035d01f60048dd480f70024139407380125172037c00928c501ae00488fe80cf00242ce4065801223ea030c009217d0176004921e80af00240f2404f80121b6a026c0090d1900fe2ae80168077004400280110bf201349f481f300d2)))) (q (q (ReplayFast.packedGroup 6 0x20d4034908b008e0bcc0ff8012800700140018621001200ac078806900b6014402e802f007223c4a04879b2072019c00793e907820302007c009000a03c42fc8069001e1894a1293132622180c1c8400f801200ac00280030c420144021869b01e201a437186e10216158c3018e1b1795000e004800501e201a404e802b0096031c08688f1001200140788069013a031c00780bd014a2074015804b0d9604342fc811d2812010c70d83c10f361e8c008810127d21e9c4108067056e128c0618003179609942b181390106164a007c009000a180c0784005801e002400280470c3a008408a806b008201ea007c0210012003c00b8030801f0024015800f0096005401d400f801e002406380178c3a0152007c009001e005630e80a1008d003e05d80a280130054015800f0012011c16f8017007600f45f74017802a0b7c0138009008e1b2c01f801700864f6ca3a8247085e01b402f834b0aca1edc3dc880d10ea3d3c292403f802a003c16f803f0042002402386cb01c60d6c01e80e5208d005e34d803f0042005400480470c3e011400b90a710de21d485987b10f9602d43e2922d01ca0e2c0fb81ff21fd005e0c18563030e005a022c69b002a0b7c013834d0f661ee48458875015a181406b90a6807f00540078009008e187c365805d007a0b7c07e9046804f003c05c83250d5a4f6c0138255008a01ba00ac01500fe010400480470c3e00ba00ac009008e187c0178021075a0342007c009008e187c00a802b098a17fc010804300a2040c2d1869b0012011c30f800f005e017407e80b502e61e6c1e0894d09ae00fa00ac009008e187c00a822d00fe00e200ac04100fe145c0874009800a01cc032806900120054092802d0aca1d1c84f842f0ffa51d4966903929b2010a004c06500d202840068009030e02fc05a40658056014401d882900e60d440fc8064807300e402d40738b4e01ca05ad133005a0bca039c06700e502b600383be807f00fc0368474814f0e4c02340a5826a031a04fc135007502668088dfb010e405a016c1350029007600e802d027d025e0278f2880a7014c3f640958a261444074400980ba07e40044091809e2362039c06d007e386403980db005a5142047c06701b5005e01f806d002d00de1ff8036810f100401b4085880600da041c405006d01d603a803680ef01dc01b407980f200da040c5210321005e29f801680e7150400b406d8882005a035c55b002d019e26d801680c3018c23f405982762962029c5b70fad013e07a80b325b203ea01cc1d300a5006600c90b10ef900d628c9122805700ac01c815106ee1aac02c863526a60b4438c803514960d540e0842f093e0244070854528c214bc00b808f09be02b407f804f0c0e00dc70d825e809f1b0c02180470206168c7b3861f005e125402e40398dfe02d401c935303b222f437f875501a900e6355802b807200ac35080590dfe181c376806d037a018402784ef0de64774159806b006e180435f86532452019c317406b80561a8401c86ff00da016430386ed00c2013c27786f309ba00dc3008041067a09140358653040e18ba030c09f07f5013e01580390d42180437f82c7009e010449a818d0bad013e01586a1007201b402786ff00b2018430380370c0222f435f806b05c2082c89193630af6291c0d5404f8056181c01c86a10c02016437f83d905320b1c38c88b900d61184027406d8a3200aa035c03904ce00aa033c20b006e0c3c83288ad001605ea01cc6ed00561a8412480390c6a081201cc7550dfe00ac35086f700ce01ac35f8519027600e2035c06b0056180403383d900b227843aa88bd0ac2021c10586bf26c60bec28c813b01563bf2035c24913310186030823680cf181c015c0590dfe00ac814862b250500ae45e80590056008419f811b000100ae35493530c6a0ab40158059006a1c640e08609098a0b84153930d06160812015c059008600ac00880c300ce01b419f8021017a47e43d088191b62096c023406780b23582015c25b008e00ac08181ff004222f408b402b808e187402c804312fa011c0338d7b0055019e023861d00b2010c2d185bd103222f403580130aa236da015d133005501663ae87ad00b20a9c0f3806705aa01042fc893501a60382033c7ad00b20a9c3538ddd27b601bc280864280b31eb40f3863b0dfe198425f84cb12724f6a02ac005008d013e1be837b0dfe1904330402185a61c340278661016e00844ed404f86a6019c01080b705a61c340398059004227b4946870d06a602dc027856100aa0b4c304809728ea255444883350e41016602c802106a60b4c05b870d040e007c1dd86e900e7276c33040598042015401b80b7008e0d4c72e82d30e1a01641e4800d00e6029c1a28099010a11c400b80ed023d01ce006805501660d4c72e82d30e1a0a1c04084ab09960d14702803b066a01cc1cd869d06ae02142f5801680b3008405b83530e1a013c0778669016e0eec02c82d306a61c34027855d0736357c6f440558a3e008697c80550042094404180dd1cba38141b685170685020e72e85348103033c330405580420d4c04c8e5d05a602dc1438283178a01542358da907710086062812100420b4c1a98287014a381497c82830132397405b88e104f208246d490c70b6a020429883b88043032c06480c500420e1415d4021816e) (q (ReplayFast.packedGroup 5 0xc90383ab07f63d5c8098efd074209e40d981091f6607d4030400d800a00cc038801100720084329865f004e13f4279800d0416015c02088e126660094025400d89e613f40388009000a00e49b1800d2666026c04389ed0026118430b40278cbe194c01080090086001c0234013804e004a003c0050072001c105850d00ae0104470933304a200fc194404780ee01e4038800505ea039c9b189f1266603ac14d800d092210a2021c653031100ce008803c804f37d411f8ff28007001406f80470005001e0028203264e18f2002c02100220024016801d007a00ac00282f707e200cc10e8001009a18ac6d68d99000d001601e80b30086009c002404da0e240cc4c485b101620a140b340338f560fc41ae8044804b000401980250ba64a1a006c3b11fe900160068004809700340b64047801a14ca001c7d10005011600682fe808700343c1403f801a4fba01ec00d29ed00ee76f800280731a9400140358e0a000a018c6bf0005005e0208b7e802b000c30380030a32000c2888003001a04ec78180151106005c0189010802f000c300800d002a06ac8d0878303fe3ee200ac017002a37ea00bc0030a2a058c8fa8e9711f206647814015800601c40b593391e06036427e85150131003e0208244801b000c35f8003002a144400681cf0006181c00b80110276003c0d54017800618040088015025a00b417b802b012a02cc02c8017059638144e340218c02000a00ac0030c0e008409a8014806300f443140158006004409d800f801e00540ae400f8006004409d802d005e360c3518083001e3bf4278925d07d2037c769809b020d00be9ff91230116022477e8f03019a007c01b83fb1dfd00b62fe8002804f00f40a0401d8a22000a00bc0030a32247200ac003005618042fe8e05002a005c105865f072a00849b193b51bf207ac00e8029011a060400580128043000c3008e050416144428c813b0156102c7694017806a000a00ac0030c020f64236846114163c7c3748b9728a2020404740139f6a3ecc0438db880231464001400f9b06021477f40098c0e000a003cdf31f6208fc7f8400586e6024c4414003800e00ac002802101ee002405980030221001e0028119004203f400481f9000d00260158005012a01a4010810301ee000c04840078166000c661802c800b0014015804d0d820dcc001804f0d9a1e94a0480d0800b00140e98006800b002400280690206011c02781350056000c46c86c10cd63d8c0284007809e000c0038f290249002600281d3001a00ac02e804f00761b0403480a6800b074c01580f7009e000c0028097015e027a002c02b01ee013c001802d024a) (ReplayFast.packedGroup 3 0x1041228df5004600ec029865f00fa1eea007c013004200340048017001e37d40118db905f6197c9b19333139e2912007c0110012003c008800911f200bc010800d0166004402c803d123a059c00c8044802f004c01a800d0022002400b912320e2538447c832d13621984017860f0162059a00bc0210012008c6dc865f148a010403e89b08027001400d8021001a00440049065237246846c18db9070600448328d83004200248d08db90026088c020803b1b8e00a427c838080270d7c48e400d80220024038803300f201d40068015010a020c010801300464684a6f8fb50476002c00b80008027004400484fd09ea))) (q (ReplayFast.packedGroup 2 0x77400093331bb5003e6dc8003108d002e13c800307f5001e00980050042003400880090072002c0f6820b127e37dc6fa80230082194c32f8dff1bc6001c24880f3052a13e42798dfd015206a499983b512ce0002005c013004200340088009001e005c0058db91f6a3ecc89180370029005e01080110012) (q (ReplayFast.packedGroup 1 0x74016800d002200240108013000e13f427a800b001e000c00282f507560fec00f83a1011237d46cd8dfd1b06012403181b30212053c3a6841d03b6) (ReplayFast.packedGroup 0 0x310056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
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
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7713,(R u1 Z4 1)⟩,⟨(R u26 Z882 26),Z4843,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1822,Z5687,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6848,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z166,Z3923,Z166,Z166⟩,⟨Z1119,(R (R Z5138 u84 84) u106 106),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z5994,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6970,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4348,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1361,Z5312,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z6402,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3293 126),(R Z7131 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4584 u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1603 u93 93),(R (R Z5549 u93 93) u106 106),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2439 107),Z6737,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,Z7769,(R u65 Z25 65)⟩,⟨Z932,Z4882,Z932,Z932⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5730,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 Z2792 62),Z6875,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4011 u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6063 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3045 121),Z7016,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4404 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5448,Z1381,Z1381⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨Z2507,Z6758,Z2507,Z2507⟩,⟨Z3568,Z7496,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5067 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1905 117),(R Z5769 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2860 120),Z6900,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4143 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1199,(R Z5229 u93 93),Z1199,Z1199⟩,⟨(R u120 Z2062 120),Z6146,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7057,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4467,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1443 u90 90),Z5486,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2346 u125 125),Z6602,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R Z4766 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5616 u106 106),Z1712,Z1712⟩,⟨(R Z2585 u58 58),Z6800,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3611,Z7541,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1086,(R (R Z5109 u84 84) u93 93),Z1086,Z1086⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6923,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4200 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5267,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2126 121),(R Z6254 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3232 u64 64),Z7100,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z540,Z4524,Z540,Z540⟩,⟨Z1564,(R (R Z5522 u93 93) u106 106),Z1564,Z1564⟩,⟨(R (R Z2396 u78 78) u106 106),Z6715,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3452,Z7262,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),(R Z4815 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z5655,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2645 116),Z6824,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3661,Z7605,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7738 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4849 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5693,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6853,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3947,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1127 u118 118),(R Z5146 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z6010,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4370 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z5421 u93 93) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),Z6414,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3303 126),Z7138,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4624,Z625,Z625⟩,⟨(R u16 Z1614 16),(R Z5561 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2446 107),Z6741,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3525,(R Z7343 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7809,(R u65 Z29 65)⟩,⟨Z941,Z4888,Z941,Z941⟩,⟨(R u108 Z1862 108),Z5737,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2843,Z6885,Z2843,Z2843⟩⟩,⟨⟨(R Z294 u78 78),Z4026,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5182 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z6082,Z2024,Z2024⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7040,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4422,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1388,Z5457,Z1388,Z1388⟩,⟨Z2319,Z6522,Z2319,Z2319⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4704,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u1 Z1674 1),Z5596,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6766,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7512 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,(R Z5089 u84 84),Z1028,Z1028⟩,⟨Z1924,(R Z5778 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2865 117),Z6906,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4152 u84 84) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),(R Z5237 u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2070 120),Z6178,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z3182 62),Z7061,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z514,(R Z4474 u106 106),Z514,Z514⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨(R u62 Z2354 62),Z6626,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4778,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1726,Z5630,Z1726,Z1726⟩,⟨Z2596,(R Z6808 u28 28),Z2596,Z2596⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5117 u84 84) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,Z5862,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6946,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5272 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6274,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3246,Z7106,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z551 16),Z4532,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1574,(R Z5527 u93 93),Z1574,Z1574⟩,⟨Z2415,Z6720,Z2415,Z2415⟩,⟨Z3469,Z7271,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R Z4825 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5662,Z1771,Z1771⟩,⟨(R u116 Z2649 116),Z6832,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3670,Z7613,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R Z7743 u28 28),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z4861 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1849 108),Z5701,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u117 Z2764 117),Z6860,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3990,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5151 u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6031,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4383 u93 93) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6430,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4648,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1643,(R Z5570 u93 93),Z1643,Z1643⟩,⟨(R u16 Z2469 16),Z6747,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3545,(R Z7355 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z7834,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5058 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z5746,Z1876,Z1876⟩,⟨(R Z2850 u56 56),Z6890,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4044,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1172 71),Z5209,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,Z6114,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7046,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4432 u106 106),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨Z2326,(R Z6542 u28 28),Z2326,Z2326⟩,⟨Z3357,Z7183,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R Z4755 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6773,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7522 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R Z5096 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1934,Z5817,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6912,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4166 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5250,Z1222,Z1222⟩,⟨(R u120 Z2076 120),Z6202,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3202 126),Z7084,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z520,Z4494,Z520,Z520⟩,⟨(R Z1472 u30 30),(R Z5510 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2362 62),Z6650,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4801,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1744,Z5636,Z1744,Z1744⟩,⟨Z2629,Z6812,Z2629,Z2629⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1104,(R Z5125 u84 84),Z1104,Z1104⟩,⟨Z1965,Z5959,Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z6952,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4320,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5286,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3257,Z7120,Z3257,Z3257⟩⟩,⟨⟨(R u108 Z576 108),(R Z4561 u106 106),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1586,(R Z5535 u93 93),Z1586,Z1586⟩,⟨(R Z2427 u43 43),Z6725,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z7284,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),Z4832,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),(R Z5667 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2657,Z6838,Z2657,Z2657⟩,⟨Z3675,(R Z7688 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R Z7751 u28 28),(R u65 Z20 65)⟩,⟨Z922,(R Z4867 u106 106),Z922,Z922⟩,⟨(R u116 Z1854 116),(R Z5712 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6866,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4001,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5165 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6047,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7001,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4394 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6454 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3322,Z7155,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4652,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1655 u80 80),(R Z5579 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2486 108),Z6753,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3550,Z7378,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5062 u84 84),Z971,Z971⟩,⟨(R Z1897 u53 53),(R Z5763 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6894,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4134 u84 84) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨(R Z2053 u56 56),(R Z6131 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7052,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4450,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1430,(R Z5468 u106 106),Z1430,Z1430⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),(R Z4760 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5610 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R Z6796 u28 28),Z2579,Z2579⟩,⟨Z3596,(R Z7526 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5104 u84 84) u93 93),Z1076,Z1076⟩,⟨Z1945,Z5827,Z1945,Z1945⟩,⟨(R u120 Z2914 120),Z6919,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5256,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),Z6222,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),Z7092,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4508,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1554,(R Z5515 u93 93),Z1554,Z1554⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6678,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3445,(R Z7250 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z811,Z4811,Z811,Z811⟩,⟨(R Z1759 u106 106),Z5645,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2637 u52 52),Z6818,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,(R Z3903 u84 84),Z161,Z161⟩,⟨Z1110,(R Z5131 u84 84),Z1110,Z1110⟩,⟨(R Z1974 u118 118),Z5978,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2949 121),Z6963,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4332 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z5296,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6378,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3261 u125 125),Z7127,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z586,(R Z4568 u106 106),Z586,Z586⟩,⟨Z1598,(R (R Z5543 u93 93) u106 106),Z1598,Z1598⟩,⟨(R u107 Z2434 107),Z6731,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,(R Z7310 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z875 26),Z4838,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1808 107),Z5681,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3694,(R Z7694 u28 28),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7733 u28 28),(R u1 Z5 1)⟩,⟨Z887,Z4844,Z887,Z887⟩,⟨Z1825,Z5688,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6849,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R Z188 u84 84),Z3931,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1124 u118 118),(R Z5140 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),Z5998,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),(R Z5418 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3294 126),(R Z7132 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z599,(R Z4587 u106 106),Z599,Z599⟩,⟨Z1604,(R (R Z5550 u93 93) u106 106),Z1604,Z1604⟩,⟨(R u107 Z2440 107),(R Z6738 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,Z7332,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7771,(R u65 Z26 65)⟩,⟨Z935,Z4883,Z935,Z935⟩,⟨(R u108 Z1859 108),Z5731,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6877,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨Z270,Z4019,Z270,Z270⟩,⟨(R u71 Z1158 71),(R Z5176 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6070,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7026,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4415 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨Z2310,Z6506,Z2310,Z2310⟩,⟨Z3333,Z7164,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4688,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6759,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7501,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5071 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u117 Z1911 117),(R Z5772 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2862 117),Z6901,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4149 u84 84) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5233 u93 93),Z1203,Z1203⟩,⟨(R u120 Z2064 120),Z6150,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,Z4468,Z493,Z493⟩,⟨(R (R Z1444 u84 84) u90 90),Z5488,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6606,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,Z7219,Z3385,Z3385⟩⟩,⟨⟨(R Z754 u80 80),(R Z4767 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1718,Z5625,Z1718,Z1718⟩,⟨(R (R Z2586 u52 52) u58 58),Z6801,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3613,Z7546,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5113 u84 84) u93 93),Z1088,Z1088⟩,⟨Z1952,Z5845,Z1952,Z1952⟩,⟨(R u57 Z2938 57),Z6924,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,(R Z4213 u106 106),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5269 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),Z7101,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,Z4527,Z546,Z546⟩,⟨Z1566,(R Z5524 u93 93),Z1566,Z1566⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3454,Z7265,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4816 u93 93) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z5656,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2646 116),(R Z6829 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3663,Z7606,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7740 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4853,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,Z5696,Z1845,Z1845⟩,⟨(R u117 Z2757 117),Z6855,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z192 u84 84),Z3955,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1128 u118 118),(R Z5147 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6984,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4371 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),(R Z5424 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2235 107),Z6418,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7145,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z638,Z4630,Z638,Z638⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6742,Z2451,Z2451⟩,⟨Z3528,Z7345,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7818,(R u65 Z30 65)⟩,⟨Z942,Z4892,Z942,Z942⟩,⟨(R u116 Z1863 116),Z5741,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6887,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4027,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5185 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6090,Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z7042,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4429 u106 106),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1389,Z5458,Z1389,Z1389⟩,⟨Z2320,Z6530,Z2320,Z2320⟩,⟨Z3352,Z7180,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4732,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5597,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z6769 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7513,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5090 u84 84),Z1044,Z1044⟩,⟨Z1925,(R Z5781 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2866 117),Z6909,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4158 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z5241,Z1210,Z1210⟩,⟨(R u120 Z2072 120),Z6182,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z3191 62),Z7063,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4482,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1469 u30 30),Z5502,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2356 62),Z6630,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z7230,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4782,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1729,Z5631,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z6809,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3619,(R Z7578 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5119 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1959,Z5868,Z1959,Z1959⟩,⟨(R u57 Z2942 57),Z6947,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5275 u106 106),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2161 u58 58),Z6350,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3247,Z7110,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z557 16),Z4548,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1578,(R Z5530 u93 93),Z1578,Z1578⟩,⟨Z2417,(R Z6721 u28 28),Z2417,Z2417⟩,⟨Z3471,Z7273,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4826,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5664 u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2651,Z6833,Z2651,Z2651⟩,⟨Z3671,Z7615,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7745 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4862 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z5707,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6862,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3992,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5152 u84 84) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6034,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6994 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4384 u93 93) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R Z5433 u106 106),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6438,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),Z4649,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1650,(R Z5571 u93 93),Z1650,Z1650⟩,⟨(R (R Z2475 u44 44) u64 64),Z6748,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3546,Z7370,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R Z5059 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5752,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6891 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4046,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5211,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6118,Z2041,Z2041⟩,⟨Z3071,Z7047,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z458 14),Z4439,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1393,(R Z5465 u106 106),Z1393,Z1393⟩,⟨Z2330,(R Z6550 u28 28),Z2330,Z2330⟩,⟨Z3359,Z7203,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R Z4756 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5606,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6774,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z7523 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),(R Z5101 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1936,Z5818,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6914,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),Z5251,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2078,Z6206,Z2078,Z2078⟩,⟨(R u126 Z3203 126),(R Z7085 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4505,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1541 126),(R (R Z5511 u93 93) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6654,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3428,Z7245,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4803 u106 106),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1750,Z5637,Z1750,Z1750⟩,⟨Z2632,Z6813,Z2632,Z2632⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,⟨Z1105,(R Z5126 u84 84),Z1105,Z1105⟩,⟨Z1968,Z5962,Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6954,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4322,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5290,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6366,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3258 u125 125),Z7121,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z580,(R Z4563 u106 106),Z580,Z580⟩,⟨Z1588,(R Z5536 u93 93),Z1588,Z1588⟩,⟨(R u107 Z2428 107),Z6726,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,Z7307,Z3500,Z3500⟩⟩,⟨⟨Z864,Z4833,Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z5670 u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2658,(R Z6839 u28 28),Z2658,Z2658⟩,⟨Z3689,(R Z7689 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7753 u28 28),(R u65 Z21 65)⟩,⟨Z924,Z4876,Z924,Z924⟩,⟨(R u108 Z1855 108),(R Z5715 u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6868,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4002,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6050,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),Z7002,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4396 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨(R u108 Z2286 108),Z6490,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3323,Z7157,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4654,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R Z1656 u80 80),(R Z5586 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2491 108),(R Z6754 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,Z7489,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5063 u84 84) u106 106),Z973,Z973⟩,⟨Z1899,(R Z5766 u106 106),Z1899,Z1899⟩,⟨(R u120 Z2856 120),Z6895,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4136 u84 84) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,Z5221,Z1187,Z1187⟩,⟨(R Z2054 u56 56),Z6134,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7054,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4461,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1439,(R Z5471 u106 106),Z1439,Z1439⟩,⟨(R Z2342 u125 125),Z6574,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3378,Z7210,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),(R Z4761 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5611 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6797,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3606,(R Z7530 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R (R Z5105 u84 84) u93 93) u106 106),Z1077,Z1077⟩,⟨Z1946,Z5830,Z1946,Z1946⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6920,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5258 u106 106),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6230,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7096,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z531,Z4510,Z531,Z531⟩,⟨Z1557,(R Z5519 u93 93),Z1557,Z1557⟩,⟨(R u126 Z2377 126),Z6686,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7252 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),Z4812,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5646,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2638 u52 52),(R Z6819 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,Z3914,Z162,Z162⟩,⟨Z1113,(R Z5132 u84 84),Z1113,Z1113⟩,⟨(R Z1975 u118 118),Z5982,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z6964,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4340,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6382,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3263 u125 125),(R Z7128 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4570 u106 106),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1600 u93 93),(R (R Z5544 u93 93) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2435,Z6732,Z2435,Z2435⟩,⟨Z3506,Z7311,Z3506,Z3506⟩⟩,⟨⟨Z877,(R Z4839 u106 106),Z877,Z877⟩,⟨Z1814,Z5682,Z1814,Z1814⟩,⟨(R u116 Z2694 116),(R Z6843 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3696,(R Z7696 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7734 u28 28),(R u1 Z6 1)⟩,⟨Z897,Z4847,Z897,Z897⟩,⟨Z1831,Z5691,Z1831,Z1831⟩,⟨(R u116 Z2706 116),Z6850,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z189,(R Z3935 u106 106),Z189,Z189⟩,⟨(R Z1125 u118 118),(R Z5141 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z6002,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4364,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1363 u28 28),(R Z5419 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R Z6410 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7134 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4588 u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1605 u93 93),(R Z5559 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,Z6739,Z2441,Z2441⟩,⟨Z3521,(R Z7333 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7777,(R u65 Z27 65)⟩,⟨Z938,Z4884,Z938,Z938⟩,⟨(R u116 Z1860 116),Z5732,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,Z6882,Z2825,Z2825⟩⟩,⟨⟨Z285,Z4022,Z285,Z285⟩,⟨(R u71 Z1161 71),(R Z5177 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7037,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4416 u93 93),Z436,Z436⟩,⟨Z1385,Z5453,Z1385,Z1385⟩,⟨Z2316,Z6510,Z2316,Z2316⟩,⟨Z3339,Z7166,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4701,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6761,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7502 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5072 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1914 117),(R Z5773 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),Z6903,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4150 u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z5234 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2068 120),Z6151,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7059,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z496,Z4470,Z496,Z496⟩,⟨(R Z1445 u84 84),Z5492,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2348,Z6610,Z2348,Z2348⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4772,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1723,Z5626,Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z6803,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R (R Z5114 u84 84) u93 93),Z1092,Z1092⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z6925,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4215 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),(R Z5270 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2145,Z6266,Z2145,Z2145⟩,⟨(R Z3234 u64 64),Z7102,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z547 16),Z4528,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1568,(R Z5525 u93 93),Z1568,Z1568⟩,⟨Z2404,Z6718,Z2404,Z2404⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R Z4820 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z6830,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3665,Z7607,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7741 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),Z4857,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1846 108),Z5697,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2758 117),Z6857,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z194,(R Z3978 u84 84),Z194,Z194⟩,⟨Z1129,(R (R Z5149 u84 84) u106 106),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6026,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6985,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4374 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R Z5425 u93 93),Z1368,Z1368⟩,⟨(R u107 Z2241 107),Z6422,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7146,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4643,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1633,(R Z5566 u93 93),Z1633,Z1633⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨Z3531,Z7346,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7820,(R u65 Z31 65)⟩,⟨Z943,Z4896,Z943,Z943⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5742,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6888,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z296,Z4030,Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5192 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2031,Z6098,Z2031,Z2031⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4430 u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1390,Z5459,Z1390,Z1390⟩,⟨Z2321,(R Z6534 u28 28),Z2321,Z2321⟩,⟨Z3353,Z7181,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R Z4751 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z5598 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6771,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3579,Z7515,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u53 53),(R Z5091 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,(R Z5782 u106 106),Z1928,Z1928⟩,⟨Z2868,Z6910,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),(R Z4162 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),Z5245,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2073 120),Z6190,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7065,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4486,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1470 u30 30),Z5508,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6634,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3424,(R Z7238 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4799 u93 93),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1735,Z5632,Z1735,Z1735⟩,⟨(R Z2611 u118 118),Z6810,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3620,Z7580,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5120 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨(R u57 Z2943 57),Z6948,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4315 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5276 u106 106),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6354,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3254,Z7111,Z3254,Z3254⟩⟩,⟨⟨Z574,(R Z4559 u106 106),Z574,Z574⟩,⟨Z1584,(R Z5531 u93 93),Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z6723,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),(R Z4828 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5665 u106 106),Z1788,Z1788⟩,⟨Z2655,Z6834,Z2655,Z2655⟩,⟨Z3672,Z7622,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R Z7747 u28 28),(R u1 Z18 1)⟩,⟨Z917,(R Z4863 u106 106),Z917,Z917⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5710 u106 106),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6863,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3995 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5155 u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6038,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z6995 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4391 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6446,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4650,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1653 u80 80),(R Z5575 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2481 108),Z6750,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3547,Z7372,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5060 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1894 u53 53),(R Z5761 u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6892,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4130 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5212 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z6126,Z2048,Z2048⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7048,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4440,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1426,(R Z5466 u106 106),Z1426,Z1426⟩,⟨Z2332,(R Z6558 u28 28),Z2332,Z2332⟩,⟨Z3372,(R Z7205 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z4757 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5607,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6776,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R Z7524 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1062 117),(R (R Z5102 u84 84) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6916,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),Z5252,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z7088,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z525,Z4506,Z525,Z525⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5513 u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2365 62),Z6662,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R Z7248 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z777 16),Z4805,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1751,Z5641,Z1751,Z1751⟩,⟨Z2633,Z6815,Z2633,Z2633⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z157,Z3886,Z157,Z157⟩,⟨Z1107,(R Z5127 u84 84),Z1107,Z1107⟩,⟨(R Z1971 u118 118),Z5966,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2947 57),Z6960,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4328,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6370,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3259 u125 125),Z7122,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4564 u106 106),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1589,(R Z5540 u93 93),Z1589,Z1589⟩,⟨Z2430,Z6728,Z2430,Z2430⟩,⟨Z3501,Z7308,Z3501,Z3501⟩⟩,⟨⟨(R u26 Z866 26),Z4836,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1796 107),(R Z5671 u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩,⟨Z3690,(R Z7690 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7760 u28 28),(R u65 Z22 65)⟩,⟨Z926,Z4877,Z926,Z926⟩,⟨(R u116 Z1856 116),(R Z5716 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 Z2789 62),Z6869,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4003,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5170 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6058,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),Z7009,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4400 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,(R Z5444 u106 106),Z1378,Z1378⟩,⟨(R u108 Z2287 108),(R Z6494 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4666,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R Z1657 u80 80),Z5587,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2497 108),Z6756,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3564,(R Z7491 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5065 u84 84),Z976,Z976⟩,⟨(R u117 Z1900 117),(R Z5767 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2858 120),Z6896,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4138 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1193,(R Z5223 u93 93),Z1193,Z1193⟩,⟨(R Z2055 u56 56),Z6138,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7055,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4462,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5472 u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z6582,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3380,Z7212,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),(R Z4762 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5612 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6798,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3609,Z7532,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5107 u84 84) u93 93),Z1079,Z1079⟩,⟨Z1949,Z5831,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6921,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4187 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5262,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6242,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3211,(R Z7097 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z535 107),(R Z4514 u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,(R Z5520 u93 93),Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6706,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z7258,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z4813 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨(R u116 Z2642 116),Z6821,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3656,(R Z7594 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z163,Z3915,Z163,Z163⟩,⟨Z1114,(R Z5133 u84 84),Z1114,Z1114⟩,⟨(R Z1976 u118 118),Z5986,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),Z6965,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4343,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1359,Z5302,Z1359,Z1359⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6390,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7129 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4571 u106 106),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1601 u93 93),(R (R Z5545 u93 93) u106 106),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2437,Z6734,Z2437,Z2437⟩,⟨Z3509,Z7313,Z3509,Z3509⟩⟩,⟨⟨(R u26 Z878 26),Z4841,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6845 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3707,Z7705,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7736 u28 28),(R u1 Z7 1)⟩,⟨Z909,Z4848,Z909,Z909⟩,⟨(R (R Z1839 u44 44) u52 52),Z5692,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6851,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),Z3943,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1126 u118 118),(R Z5142 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6977,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4368,Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z5420 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6411 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),(R Z7136 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4623,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1606,(R Z5560 u93 93),Z1606,Z1606⟩,⟨(R u107 Z2444 107),Z6740,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3524,Z7336,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,Z7800,(R u65 Z28 65)⟩,⟨Z940,Z4887,Z940,Z940⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5736,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2842,Z6884,Z2842,Z2842⟩⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,⟨(R u71 Z1163 71),(R Z5181 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6078,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z7039,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,(R Z4419 u93 93),Z440,Z440⟩,⟨Z1386,(R Z5454 u106 106),Z1386,Z1386⟩,⟨Z2318,Z6514,Z2318,Z2318⟩,⟨Z3341,Z7174,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4702,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u1 Z1672 1),Z5593,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6763,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3572,Z7503,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5088 u84 84) u93 93),Z1023,Z1023⟩,⟨Z1919,(R Z5777 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2864 117),Z6904,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4151 u84 84) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),Z5235,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2069,Z6166,Z2069,Z2069⟩,⟨(R u62 Z3181 62),Z7060,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z499,Z4472,Z499,Z499⟩,⟨(R (R Z1446 u84 84) u90 90),Z5498,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6618,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z7222,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4774 u106 106),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1724,Z5627,Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6807,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3615,Z7549,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R Z5116 u84 84),Z1095,Z1095⟩,⟨Z1955,Z5855,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6927,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4216 u106 106),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1276 121),(R Z5271 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6270,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3235 u64 64),Z7104,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z548,Z4530,Z548,Z548⟩,⟨Z1571,(R Z5526 u93 93),Z1571,Z1571⟩,⟨Z2409,Z6719,Z2409,Z2409⟩,⟨Z3458,Z7269,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),(R Z4824 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5661,Z1768,Z1768⟩,⟨(R u116 Z2648 116),Z6831,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3668,Z7611,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4860 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z5700,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2761 117),Z6858,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3979 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5150 u84 84) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6030,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4380 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1369,(R Z5429 u93 93),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6426,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3306 126),Z7147,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4644,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1637,(R Z5567 u93 93),Z1637,Z1637⟩,⟨(R u16 Z2463 16),Z6745,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3534,(R Z7353 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7824,(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z4903,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R (R Z2849 u53 53) u56 56),Z6889,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4042,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5208 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2032,Z6102,Z2032,Z2032⟩,⟨(R u121 Z3059 121),Z7045,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4431 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1391,Z5462,Z1391,Z1391⟩,⟨Z2323,(R Z6538 u28 28),Z2323,Z2323⟩,⟨Z3355,Z7182,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4754 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7517,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u53 53),(R (R Z5092 u84 84) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1931,(R Z5788 u106 106),Z1931,Z1931⟩,⟨Z2869,Z6911,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z324 71),(R Z4163 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R Z5248 u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),(R Z6194 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3200 126),Z7082,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4490,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1471 u30 30),(R Z5509 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2360 62),Z6642,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7240,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4800,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1741,Z5633,Z1741,Z1741⟩,⟨Z2613,Z6811,Z2613,Z2613⟩,⟨Z3633,Z7581,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨Z1963,Z5958,Z1963,Z1963⟩,⟨(R u57 Z2944 57),(R Z6949 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5285,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6358,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3255,(R Z7118 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z575,(R Z4560 u106 106),Z575,Z575⟩,⟨Z1585,(R (R Z5532 u93 93) u106 106),Z1585,Z1585⟩,⟨(R Z2426 u43 43),Z6724,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3489,Z7278,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),Z4830,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),(R Z5666 u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2656,Z6836,Z2656,Z2656⟩,⟨Z3674,(R Z7633 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7749 u28 28),(R u65 Z19 65)⟩,⟨Z919,(R Z4866 u106 106),Z919,Z919⟩,⟨(R u108 Z1853 108),(R Z5711 u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6864,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3997,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5156 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R Z6996 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4392 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6450,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4651,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1654,(R Z5576 u93 93),Z1654,Z1654⟩,⟨(R u108 Z2485 108),Z6751,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3548,Z7377,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5061 u84 84),Z969,Z969⟩,⟨(R Z1895 u53 53),(R Z5762 u106 106),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6893,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,Z5216,Z1177,Z1177⟩,⟨Z2052,(R Z6130 u28 28),Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7050,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4446,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1427,(R Z5467 u106 106),Z1427,Z1427⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨Z3373,Z7207,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4758 u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5609 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6795,Z2560,Z2560⟩,⟨Z3595,(R Z7525 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),(R (R Z5103 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1943,Z5826,Z1943,Z1943⟩,⟨(R u120 Z2912 120),Z6918,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4172 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),Z5253,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2089 57),Z6214,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z7090,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4507,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,(R Z5514 u93 93),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6670,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3443,(R Z7249 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u16 Z783 16),Z4806,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1757,Z5642,Z1757,Z1757⟩,⟨(R Z2635 u52 52),Z6817,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3895,Z160,Z160⟩,⟨Z1108,(R (R Z5128 u84 84) u106 106),Z1108,Z1108⟩,⟨(R Z1973 u118 118),Z5974,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6961 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4331 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6374,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3260 u125 125),Z7123,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4566 u106 106),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1597,(R Z5541 u93 93),Z1597,Z1597⟩,⟨(R u107 Z2433 107),Z6730,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3503,Z7309,Z3503,Z3503⟩⟩,⟨⟨(R u26 Z873 26),Z4837,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1799 107),Z5680,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩,⟨Z3691,(R Z7692 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7762 u28 28),(R u65 Z23 65)⟩,⟨Z930,Z4881,Z930,Z930⟩,⟨Z1857,Z5725,Z1857,Z1857⟩,⟨(R u62 Z2790 62),Z6873,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,(R Z4010 u106 106),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5171 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6062 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z7011,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4403 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5446,Z1379,Z1379⟩,⟨(R u108 (R Z2294 u106 106) 108),Z6498,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3326,Z7160,Z3326,Z3326⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4667,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1658 u80 80),(R Z5588 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2504 u80 80),Z6757,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5066 u84 84),Z982,Z982⟩,⟨(R u117 Z1903 117),(R Z5768 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2859 120),Z6898,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4142 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1194,(R (R Z5225 u93 93) u106 106),Z1194,Z1194⟩,⟨(R u120 Z2059 120),Z6142,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7056,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4464,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5481,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6598,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3382,Z7216,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R Z4763 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z5615 u106 106),Z1706,Z1706⟩,⟨(R (R Z2584 u52 52) u58 58),Z6799,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3610,Z7539,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1082,(R (R Z5108 u84 84) u93 93),Z1082,Z1082⟩,⟨Z1950,Z5837,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4196,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5266,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6250,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,Z7099,Z3231,Z3231⟩⟩,⟨⟨(R u107 Z538 107),(R Z4516 u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1563,(R Z5521 u93 93),Z1563,Z1563⟩,⟨(R u126 Z2388 126),Z6713,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7260,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),(R Z4814 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),(R Z5653 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2643 116),Z6823,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3658,(R Z7596 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z164,(R Z3918 u93 93),Z164,Z164⟩,⟨Z1116,(R Z5136 u84 84),Z1116,Z1116⟩,⟨Z1977,(R Z5990 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6966,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4344,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6398,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7130 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4583 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1602 u93 93),(R (R Z5546 u93 93) u106 106),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2438 107),Z6735,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u26 Z879 26),Z4842,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1819,Z5686,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6847 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3708,Z7707,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
