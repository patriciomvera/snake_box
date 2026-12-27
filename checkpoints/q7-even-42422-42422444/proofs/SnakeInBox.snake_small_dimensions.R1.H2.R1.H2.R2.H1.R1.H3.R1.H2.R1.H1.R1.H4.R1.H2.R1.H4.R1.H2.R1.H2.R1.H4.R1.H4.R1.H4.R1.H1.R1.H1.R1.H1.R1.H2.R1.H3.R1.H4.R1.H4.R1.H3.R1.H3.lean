import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s13095 : Store4 := (node (node (node (node (node (lf 548869) (lf 1564735) (lf 3195149) (lf 981884780365283382)) (node (lf 11879456905) (lf 1712209) (lf 3252619) (lf 1053962166686482522)) (node (lf 1008894837821472912) (lf 15772475619) (lf 136347495497735) (lf 999900283352629284)) (node (lf 11879702699) (lf 811059) (lf 105557948629032) (lf 11879702699))) (node (node (lf 1368199) (lf 9371810785588483047582) (lf 3522845) (lf 1116992771199893558)) (node (lf 12282224791) (lf 135254830006422) (lf 3359103) (lf 9372063005305799114848)) (node (lf 55528357437477) (lf 131407143526599) (lf 136348770959460) (lf 55528357437477)) (node (lf 12953460909) (lf 16712130743) (lf 136347495727144) (lf 12953460909))) (node (node (lf 1269899) (lf 9445602264933327044768) (lf 3522869) (lf 9150593972437638709312)) (node (lf 14698111123) (lf 1826911) (lf 126450682626059) (lf 936849886690279432)) (node (lf 26940786647049) (lf 129207784521898) (lf 819738701776470040) (lf 26940786647049)) (node (lf 2523172) (lf 1007725) (lf 864785693166534700) (lf 2523172))) (node (node (lf 1695879) (lf 13960298636) (lf 3408225) (lf 1035951066443415624)) (node (lf 12819095707) (lf 1843297) (lf 981884783653765174) (lf 7453250302382673575962)) (node (lf 59926672416805) (lf 140203773485263) (lf 1053925882802765848) (lf 59926672416805)) (node (lf 12819341483) (lf 2105599) (lf 1008900881242652716) (lf 12819341483)))) (node (node (node (lf 1335435) (lf 12953575607) (lf 3293455) (lf 1053942375476953142)) (node (lf 1812127763) (lf 1513254010252492816) (lf 3449251) (lf 9371981937213971415130)) (node (lf 1335331) (lf 195720318328930) (lf 119856096378970) (lf 936838888352776228)) (node (lf 12819226795) (lf 1859763) (lf 123151745351720) (lf 12819226795))) (node (node (lf 40134926082057) (lf 175926223028256) (lf 3457321) (lf 9371999931821271629878)) (node (lf 48930482233367) (lf 66526426767385) (lf 3539327) (lf 1144042956669141092)) (node (lf 88255274378863047984037892) (lf 61030076604459) (lf 1117019160754192486) (lf 88255274378863047984037892)) (node (lf 1466419) (lf 2023655) (lf 1144050653250650152) (lf 1466419))) (node (node (lf 9887652990688889487364) (lf 44535120453641) (lf 3408193) (lf 1144019866924908608)) (node (lf 156132798840844) (lf 140202833862875) (lf 864785690750451723) (lf 7453178237092054122508)) (node (lf 11745468587) (lf 7315693613) (lf 864774698050256920) (lf 11745468587)) (node (lf 101717107859607) (lf 2105533) (lf 1008900880974020652) (lf 101717107859607))) (node (node (lf 7600842271574581133446) (lf 7449731143) (lf 3375461) (lf 136347495727176)) (node (lf 1318945) (lf 12986944728738600452128) (lf 1053942375476805639) (lf 101165807894560)) (node (lf 11068532859376786292748) (lf 1958097) (lf 9372062965723380514840) (lf 11068532859376786292748)) (node (lf 12684976283) (lf 17249018081) (lf 9371954890327439704108) (lf 12684976283)))) (node (node (node (lf 2483101701) (lf 140200686117039) (lf 3490073) (lf 981884781036519478)) (node (lf 10403111059) (lf 1843409) (lf 3219847) (lf 1035951066443448416)) (node (lf 11476983971) (lf 195720318328868) (lf 123152013983755) (lf 11476983971)) (node (lf 16040583343) (lf 8121147495) (lf 139646433034280) (lf 16040583343))) (node (node (lf 9664798854) (lf 106115691421873) (lf 3522861) (lf 1053947873035092032)) (node (lf 10330573015638421454856) (lf 122610245001371) (lf 100059182333963) (lf 9372063010803357253738)) (node (lf 56628540153895) (lf 109412288176132714901618730) (lf 819738698689347608) (lf 56628540153895)) (node (lf 1499315) (lf 206716307161176) (lf 8264961094718503436332) (lf 1499315))) (node (node (lf 81605370723245044590002182) (lf 14698537163) (lf 3547567) (lf 9372062987713613070400)) (node (lf 156136825421836) (lf 140202833862863) (lf 981879282806915079) (lf 7305649320498383061004)) (node (lf 11745452195) (lf 17114718443) (lf 1053925882802536472) (lf 11745452195)) (node (lf 106115288719513) (lf 14093884496544902529086) (lf 1116987273641525292) (lf 106115288719513))) (node (node (lf 3288473609) (lf 14966989007) (lf 3539301) (lf 1144042956669141064)) (node (lf 4362346513) (lf 123709957996704) (lf 1035933474257109003) (lf 7305703376888051138596)) (node (lf 846773498580123812) (lf 17248690353) (lf 1008900880973791272) (lf 846773498580123812)) (node (lf 104466222563498) (lf 17248821441) (lf 9150620983040286703660) (lf 104466222563498)))) (node (node (node (lf 319495) (lf 17114325167) (lf 3391773) (lf 8634085132875273601078)) (node (lf 84022336846697872777953286) (lf 16510599366) (lf 3441021) (lf 8634112177562782056544)) (node (lf 15235113123) (lf 16040911075) (lf 1117015860944044043) (lf 15235113123)) (node (lf 11215841098488869093392) (lf 7986798647) (lf 1117012562409111592) (lf 11215841098488869093392))) (node (node (lf 221195) (lf 141300197630113) (lf 3375413) (lf 8486484164185122619456)) (node (lf 10805780617) (lf 14698496154) (lf 9328721960) (lf 828752500516749320)) (node (lf 1035923583015338118) (lf 129207851638955) (lf 8264916047727113371672) (lf 1035923583015338118)) (node (lf 1466515) (lf 140754200477880) (lf 9371765739143089799212) (lf 1466515))) (node (node (lf 1695889) (lf 1712331) (lf 3359067) (lf 1053962166686400584)) (node (lf 10805829787) (lf 14967070879) (lf 1053936877918584843) (lf 936849887629803542)) (node (lf 26941055131685) (lf 16040911023) (lf 8486511163792654336024) (lf 26941055131685)) (node (lf 136351858475160) (lf 1153061708850118846) (lf 8486484153190006341676) (lf 136351858475160))) (node (node (lf 9731940489) (lf 16040714443) (lf 3391851) (lf 8634085152666482901082)) (node (lf 123705863954585) (lf 6913040483) (lf 119856096297032) (lf 891813892295540772)) (node (lf 846773498580074636) (lf 974931) (lf 1008906378532012072) (lf 846773498580074636)) (node (lf 104465551409306) (lf 3514795) (lf 9372062976718496792620) (lf 104465551409306))))) (node (node (node (node (lf 155659) (lf 69823350956087) (lf 3244301) (lf 1008906378532159542)) (node (lf 11879587985) (lf 53331750412361) (lf 3375481) (lf 1117012562409193562)) (node (lf 1008911880453079192) (lf 15504007331) (lf 139647305891912) (lf 1071957877390688292)) (node (lf 12819243183) (lf 679987) (lf 981890277923356712) (lf 12819243183))) (node (node (lf 1630343) (lf 1581121) (lf 3227941) (lf 1144014369366769718)) (node (lf 6715326495144419672198) (lf 66526963769417) (lf 3383707) (lf 1117019159478976612)) (node (lf 6778331173) (lf 2040039) (lf 139646433263627) (lf 6778331173)) (node (lf 11879686289) (lf 17114783975) (lf 139646433263656) (lf 11879686289))) (node (node (lf 1400971) (lf 12027628456416746422278) (lf 3359031) (lf 1035933474257403968)) (node (lf 981871590588432522) (lf 69825498701915) (lf 136348770959400) (lf 6051225687487578062860)) (node (lf 1333091880732508196) (lf 1071985919098699946) (lf 8486322012608304431128) (lf 1333091880732508196)) (node (lf 11437512784544503578662) (lf 1007709) (lf 8633941012189639344172) (lf 11437512784544503578662))) (node (node (lf 1433759) (lf 5436465223) (lf 3440993) (lf 1117015860944044104)) (node (lf 14966579355) (lf 53332287299617) (lf 100062269456391) (lf 7453277323980437848090)) (node (lf 59926672416781) (lf 140203773485231) (lf 1116976278525476888) (lf 59926672416781)) (node (lf 12819341467) (lf 17249067233) (lf 8486511174787770613804) (lf 12819341467)))) (node (node (node (lf 1335443) (lf 17114341567) (lf 3162391) (lf 1116992771199664182)) (node (lf 1237139) (lf 15101206735) (lf 3506553) (lf 9150639022727563657306)) (node (lf 11476967587) (lf 1603340847750594596) (lf 1035947767908483083) (lf 114361558040656)) (node (lf 16040452267) (lf 16510632114) (lf 6711476264) (lf 16040452267))) (node (node (lf 79790579942186610048679940) (lf 1441187619047604256) (lf 3391789) (lf 981890277923422272)) (node (lf 48929945346057) (lf 104576584825608357357961242) (lf 774702701744422923) (lf 1144050653250650212)) (node (lf 1351842) (lf 109412288176133265261609034) (lf 1144040757645852683) (lf 1351842)) (node (lf 450611) (lf 16577781943) (lf 7084369473998944649260) (lf 450611))) (node (node (lf 11611021453) (lf 48933166964745) (lf 3440961) (lf 9150620994035402981440)) (node (lf 156136825421850) (lf 15101321423) (lf 94562832187399) (lf 6125057699778824273932)) (node (lf 11611234467) (lf 1957999) (lf 8633941001194523066392) (lf 11611234467)) (node (lf 105015642841239) (lf 2097340) (lf 94564711465004) (lf 105015642841239))) (node (node (lf 1140957193) (lf 7449862223) (lf 3391845) (lf 139646433263688)) (node (lf 4362346527) (lf 12986944727638820388896) (lf 1053942375476805643) (lf 747687704002871332)) (node (lf 11068532857727317475340) (lf 16040730801) (lf 819749693805658152) (lf 11068532857727317475340)) (node (lf 12819259563) (lf 17249018049) (lf 1035922479141126188) (lf 12819259563)))) (node (node (node (lf 2483134469) (lf 12819292335) (lf 3162395) (lf 8486484158687564480566)) (node (lf 12013756563) (lf 15101206673) (lf 3375485) (lf 1053965465221365856)) (node (lf 12013854883) (lf 61029808136231) (lf 1035951066443415563) (lf 12013854883)) (node (lf 8781505959783715651750) (lf 8121147447) (lf 1008926169741606952) (lf 8781505959783715651750))) (node (node (lf 10201669766) (lf 141300197744825) (lf 3178801) (lf 1116998268757803072)) (node (lf 1261056276323049480) (lf 14899962058) (lf 105557411561483) (lf 101165808181280)) (node (lf 88859811084653856798556166) (lf 131407411962059) (lf 83567715876888) (lf 88859811084653856798556166)) (node (lf 12282388643) (lf 25233924214) (lf 819749696892747820) (lf 12282388643))) (node (node (lf 1187979) (lf 15772278987) (lf 3227975) (lf 1008926169741606984)) (node (lf 2080595991) (lf 140202833862815) (lf 1008900880973791243) (lf 7453223273088327909388)) (node (lf 15771984035) (lf 16040943823) (lf 981868288362102808) (lf 15771984035)) (node (lf 136901614297241) (lf 14093884496544902398014) (lf 1144008871808401452) (lf 136901614297241))) (node (node (lf 5435957257) (lf 16040730831) (lf 3359079) (lf 1144050653250650184)) (node (lf 6510092321) (lf 140752589668512) (lf 1053947873035026443) (lf 7674638258362913259556)) (node (lf 792728653582860428) (lf 140753461969072) (lf 1116987273641295912) (lf 792728653582860428)) (node (lf 104466222563482) (lf 3227907) (lf 9371981911925203976236) (lf 104466222563482)))) (node (node (node (lf 581639) (lf 17114325151) (lf 3440925) (lf 9150593966940080570422)) (node (lf 10256632915856606773254) (lf 14899789974) (lf 3473789) (lf 9150621011627589025888)) (node (lf 8338730055520019054755) (lf 15504007367) (lf 1117015862219309152) (lf 8338730055520019054755)) (node (lf 11215908654132681342992) (lf 17114800375) (lf 1144034160575987752) (lf 11215908654132681342992))) (node (node (lf 352267) (lf 7121298999747529801888) (lf 3391797) (lf 9150566950839874437184)) (node (lf 1269787) (lf 6510321755) (lf 119852807553035) (lf 7305649318299359805448)) (node (lf 1035927981061849222) (lf 130857656139978) (lf 774702705502683160) (lf 1035927981061849222)) (node (lf 20669939748) (lf 1040507) (lf 864785691287486508) (lf 20669939748))) (node (node (lf 1302667) (lf 14027415693) (lf 3391835) (lf 1117012562409111624)) (node (lf 10805829783) (lf 17114587343) (lf 1116987273641295883) (lf 7453205266386399789082)) (node (lf 26941055131661) (lf 17114718415) (lf 8634085116382599184408) (lf 26941055131661)) (node (lf 1116998273120780440) (lf 1153061708849987774) (lf 8634058105779951190060) (lf 1116998273120780440))) (node (node (lf 10805715085) (lf 14966972615) (lf 3441003) (lf 9150593986731289870426)) (node (lf 106113677861009) (lf 7181475939) (lf 9328951368) (lf 909828290805055524)) (node (lf 4228259887) (lf 974899) (lf 100062269456424) (lf 4228259887)) (node (lf 1581245) (lf 3178761) (lf 8043645207327418089526) (lf 1581245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69823350956079) (lf 3162383) (lf 100062269603894)) (node (lf 14027071633) (lf 53331750363153) (lf 3408249) (lf 1144034160576069722)) (node (lf 1008911880453079184) (lf 15772442787) (lf 1008926172627337306) (lf 7674737337554715590692)) (node (lf 16040468655) (lf 2023651) (lf 1116998268757737512) (lf 16040468655))) (node (node (lf 1122313) (lf 35738356162593) (lf 3309863) (lf 9150620988537844842550)) (node (lf 1253401) (lf 53332287234073) (lf 3408255) (lf 1144040757645852772)) (node (lf 6778363941) (lf 2031846) (lf 1053968763756265483) (lf 6778363941)) (node (lf 12953460881) (lf 2089207) (lf 1117019159478976552) (lf 12953460881))) (node (node (lf 1663115) (lf 126457663250566) (lf 3424567) (lf 1053947873035321408)) (node (lf 2214813709) (lf 69825498701903) (lf 139646432772107) (lf 6272586616372495335436)) (node (lf 1333088032240467976) (lf 7315742821) (lf 8633895965198249279512) (lf 1333088032240467976)) (node (lf 11437512780695877238806) (lf 893021) (lf 9150449846254446313516) (lf 11437512780695877238806))) (node (node (lf 1695903) (lf 6376005711) (lf 3490145) (lf 126450683117640)) (node (lf 14966579351) (lf 12986944728738600517712) (lf 100062269456395) (lf 828752502127362080)) (node (lf 59926403915789) (lf 140203773452463) (lf 9150620972045170425880) (lf 59926403915789)) (node (lf 12685041835) (lf 17249067201) (lf 8634085127377715462188) (lf 12685041835)))) (node (node (node (lf 89070240874630) (lf 106115691372703) (lf 3227927) (lf 1144014369366540342)) (node (lf 1269907) (lf 1712335) (lf 3539321) (lf 9371999951612480929882)) (node (lf 12013838499) (lf 195719848542244) (lf 1117012562409111563) (lf 12013838499)) (node (lf 12819226791) (lf 2023543) (lf 126450682888232) (lf 12819226791))) (node (node (lf 79791760533807327459983364) (lf 175926222913568) (lf 3440941) (lf 1008911876090298432)) (node (lf 48930482233353) (lf 104576584825608357357895706) (lf 1008889888743620632) (lf 9150639029324633423974)) (node (lf 1409189) (lf 109412288176133265261609002) (lf 1117021358502264843) (lf 1409189)) (node (lf 417827) (lf 2023607) (lf 819749695013699628) (lf 417827))) (node (node (lf 94567664820362) (lf 48933703852041) (lf 3506497) (lf 9150639008433912496192)) (node (lf 1279072873855795212) (lf 17114603743) (lf 94562832187403) (lf 6272631652368769122316)) (node (lf 129204227498147) (lf 69826438324327) (lf 9150449835259330035736) (lf 129204227498147)) (node (lf 9076653869361651925142) (lf 2089087) (lf 1035922479140896812) (lf 9076653869361651925142))) (node (node (lf 3288473613) (lf 14027448523) (lf 3424613) (lf 1053968763756265544)) (node (lf 4362346521) (lf 123710025113761) (lf 981890277923356683) (lf 828755800930730020)) (node (lf 11068532859376786243596) (lf 2105553) (lf 94562832187432) (lf 11068532859376786243596)) (node (lf 12819194011) (lf 2105569) (lf 1116987273641754668) (lf 12819194011)))) (node (node (node (lf 73735) (lf 12819292319) (lf 3244315) (lf 9150566945342316298294)) (node (lf 1253523) (lf 1712273) (lf 3391869) (lf 1117015860944076896)) (node (lf 15235080355) (lf 13208400242012121219110) (lf 1035951068926492768) (lf 15235080355)) (node (lf 1450033) (lf 8523800679) (lf 119853479051304) (lf 1450033))) (node (node (lf 1138699) (lf 106115691323553) (lf 3211569) (lf 1144019866924679232)) (node (lf 10805780631) (lf 14899962010) (lf 4832165895) (lf 7453178234893030866952)) (node (lf 127005875298467) (lf 131407411962027) (lf 1008889885857480728) (lf 127005875298467)) (node (lf 12282388627) (lf 206716307161176) (lf 8633895976193365557292) (lf 12282388627))) (node (node (lf 1302673) (lf 15772377291) (lf 3178833) (lf 119853479051336)) (node (lf 4228112407) (lf 14967070927) (lf 94564711235595) (lf 8781388846397831544844)) (node (lf 8633859947400709554314) (lf 16040943791) (lf 9150566928849641881624) (lf 8633859947400709554314)) (node (lf 105565532897432) (lf 140203773386943) (lf 8265123224305089069100) (lf 105565532897432))) (node (node (lf 5436088337) (lf 13893198023) (lf 3408231) (lf 1008926170010091610)) (node (lf 53330676293657) (lf 140752589553824) (lf 1116998268757737483) (lf 792723700276658212)) (node (lf 846773498580123788) (lf 1007735) (lf 1144008871808172072) (lf 846773498580123788)) (node (lf 104466222497946) (lf 3318163) (lf 9150638997438796218412) (lf 104466222497946)))) (node (node (node (lf 1122439) (lf 140200551833775) (lf 3473693) (lf 1035927976699265078)) (node (lf 12282175639) (lf 16510599318) (lf 3506557) (lf 9150639026026098540640)) (node (lf 1351717) (lf 16577847527) (lf 126450683117579) (lf 1351717)) (node (lf 11879702701) (lf 16712130791) (lf 123152013983784) (lf 11879702701))) (node (node (lf 614411) (lf 9445602264933595545776) (lf 3424565) (lf 1008911876358930496)) (node (lf 10404368998033136959498) (lf 761947) (lf 123151745089547) (lf 7674584199774221926408)) (node (lf 1035927981531652230) (lf 130857656139946) (lf 9150359763266782461976) (lf 1035927981531652230)) (node (lf 2523186) (lf 1007723) (lf 8043645201829859950636) (lf 2523186))) (node (node (lf 1433739) (lf 1663117) (lf 3539291) (lf 1144034160575987784)) (node (lf 12819112095) (lf 17114587295) (lf 1116987274916986924) (lf 828752501724708890)) (node (lf 24741897609229) (lf 17114718383) (lf 9150593950447406153752) (lf 24741897609229)) (node (lf 136352328261784) (lf 1153061708313116862) (lf 9150566939844758159404) (lf 136352328261784))) (node (node (lf 11879456909) (lf 16040714439) (lf 3457387) (lf 9371954915616207143002)) (node (lf 123705863905425) (lf 6778806339) (lf 126450682888203) (lf 936849888569327652)) (node (lf 7449485359) (lf 1007715) (lf 1053942375476805672) (lf 7449485359)) (node (lf 1548461) (lf 3227913) (lf 864791190724673590) (lf 1548461))))) (node (node (node (node (lf 1204363) (lf 69823350956063) (lf 3211535) (lf 1035927976699035702)) (node (lf 14027202705) (lf 12396644407632502259728) (lf 3424633) (lf 9150621008329054142554)) (node (lf 1008911880453030032) (lf 128658297348258) (lf 119853479051275) (lf 891802892078989348)) (node (lf 11745452199) (lf 2023603) (lf 119852807815208) (lf 11745452199))) (node (node (lf 40133852274697) (lf 175926223028272) (lf 3408169) (lf 9150639002936354357302)) (node (lf 18143619768329) (lf 66526963769369) (lf 3441023) (lf 1117021358502264932)) (node (lf 6778298373) (lf 61030211084363) (lf 1117019159478976523) (lf 6778298373)) (node (lf 864788446912544912) (lf 17114783927) (lf 1117021358502264872) (lf 864788446912544912))) (node (node (lf 1155085) (lf 48933703852103) (lf 3375425) (lf 1116998268758032448)) (node (lf 6241394701) (lf 15101321435) (lf 819749693805658123) (lf 828747003226963980)) (node (lf 1333091880732491784) (lf 7315742765) (lf 9371765728147973521432) (lf 1333091880732491784)) (node (lf 105015777091735) (lf 208915397443676) (lf 981879282807144492) (lf 105015777091735))) (node (node (lf 1695919) (lf 7449747535) (lf 3514795) (lf 128649974808648)) (node (lf 14966841503) (lf 12986944728738600517664) (lf 100064887078966) (lf 936849888300892192)) (node (lf 11068262641749675245580) (lf 9372022478413690945710) (lf 9150638986443679940632) (lf 11068262641749675245580)) (node (lf 12685041819) (lf 2105593) (lf 9150593961442522431532) (lf 12685041819)))) (node (node (node (lf 872488965) (lf 140200686117047) (lf 3424537) (lf 8265123229802647207990)) (node (lf 1466515) (lf 15101206735) (lf 3187075) (lf 9372063002007264231514)) (node (lf 15235063971) (lf 1603340847750594596) (lf 1117012563684425818) (lf 15235063971)) (node (lf 16040452263) (lf 8523817079) (lf 136347495497768) (lf 16040452263))) (node (node (lf 83572548509830) (lf 106115691421881) (lf 3457325) (lf 105559827742784)) (node (lf 1261056276323049494) (lf 104576584816600607743361050) (lf 94560953106443) (lf 9372063008604333998182)) (node (lf 1368103) (lf 109412288167125515646877738) (lf 1144050653250650123) (lf 1368103)) (node (lf 417811) (lf 2039929) (lf 8043600165833586163756) (lf 417811))) (node (node (lf 253963) (lf 1663051) (lf 3522881) (lf 9371999937318829768768)) (node (lf 156136825372684) (lf 15101321375) (lf 94567328710700) (lf 828752500785184780)) (node (lf 15772000427) (lf 16040943847) (lf 83569595187224) (lf 15772000427)) (node (lf 9076653868811560468630) (lf 14093884496544902529118) (lf 1053936877918814252) (lf 9076653868811560468630))) (node (node (lf 2214731785) (lf 14027448519) (lf 3457381) (lf 1117021358502264904)) (node (lf 6509830169) (lf 140752589668560) (lf 105559827677195) (lf 828759099465662500)) (node (lf 97318390292621) (lf 1712305) (lf 981879282806915112) (lf 97318390292621)) (node (lf 12013887643) (lf 2105537) (lf 1144008871808630828) (lf 12013887643)))) (node (node (node (lf 188423) (lf 17114325175) (lf 3375389) (lf 1008906378800791606)) (node (lf 1245330) (lf 15101206673) (lf 3416479) (lf 1144037459110953056)) (node (lf 12013887651) (lf 13208400238163494748198) (lf 1053965465221333003) (lf 12013887651)) (node (lf 35737416605737) (lf 8523800631) (lf 1035947767908483112) (lf 35737416605737))) (node (node (lf 106507) (lf 106115557105825) (lf 3309873) (lf 981890278594658368)) (node (lf 12416393367) (lf 122060489179290) (lf 4832165899) (lf 6493992579054663139336)) (node (lf 127005875364007) (lf 131407411765419) (lf 8043555118842196099096) (lf 127005875364007)) (node (lf 1466531) (lf 25233924184) (lf 9150404810258172526636) (lf 1466531))) (node (node (lf 1433745) (lf 1053962173398212746) (lf 3244369) (lf 1035947767908483144)) (node (lf 6375858207) (lf 17114587355) (lf 1035922479140667403) (lf 7453178242589612261398)) (node (lf 1417261) (lf 17114718439) (lf 1008889886126374936) (lf 1417261)) (node (lf 136352328261814) (lf 1153061708850118878) (lf 981879283478380588) (lf 136352328261814))) (node (node (lf 5436219409) (lf 14966972619) (lf 3457383) (lf 8486511200076538052698)) (node (lf 106113677910169) (lf 1859683) (lf 1144019866924613643) (lf 855785095276511268)) (node (lf 846771849111306380) (lf 974947) (lf 864791188308672552) (lf 846771849111306380)) (node (lf 103366039781530) (lf 3449251) (lf 9371999926323713490988) (lf 103366039781530)))) (node (node (node (lf 1237127) (lf 140200551833759) (lf 3490077) (lf 1053942375477182518)) (node (lf 12282159251) (lf 16510402710) (lf 3539325) (lf 9371999954911015813216)) (node (lf 3020234789) (lf 16577781959) (lf 128649974808587) (lf 3020234789)) (node (lf 12953460911) (lf 2040055) (lf 1117015860944044072) (lf 12953460911))) (node (node (lf 1155211) (lf 9445602264933595480224) (lf 3473717) (lf 8634085138372831739968)) (node (lf 14698143899) (lf 794717) (lf 6711214091) (lf 738665111585325064)) (node (lf 26940786663461) (lf 130857655943338) (lf 819738699897421848) (lf 26940786663461)) (node (lf 20669939748) (lf 1007707) (lf 8265006130714777223212) (lf 20669939748))) (node (node (lf 1695883) (lf 1712269) (lf 3375457) (lf 123152013983816)) (node (lf 14966595743) (lf 9371954918371161129118) (lf 1144008871808172043) (lf 7453223280784909303834)) (node (lf 26941055082509) (lf 140203773485287) (lf 9371954879332323426328) (lf 26941055082509)) (node (lf 12819341491) (lf 17249067257) (lf 9371927868729675431980) (lf 12819341491))) (node (node (lf 10805715081) (lf 16040845519) (lf 3482023) (lf 1035947767908565082)) (node (lf 864779649745617040) (lf 7181492323) (lf 126453166161992) (lf 101166076330020)) (node (lf 7449468967) (lf 1007667) (lf 1116992771199516712) (lf 7449468967)) (node (lf 12953559213) (lf 3178765) (lf 8633941017687197483062) (lf 12953559213))))))
set_option maxRecDepth 524288 in
private def p13095 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x37606e80688ef7020c06f8068887710ec24147158e2a0eca3b6c01f0ed91de62958069008207da3b6c023053509f613e83d68ec7060c0d3472988ca126a295c043031201a2293c3e307ad14960d2844a8a3b08240d881f089af0be4185446988e611a21f5c3eb079505a628e84d70e6205a41f385268a3b14741a48037007604940b5842d034a119c187c1bf07020c3a289c3e70795142e0d58441037513f616182bb05cd10ae1a28728855f0eb40e641a3893211f41964169834614ac1c783b3055e13f428583c5007200dc01d84850906106421584330e22032428983cb03fa135c0b4876304aa1494394851c8ec713f428581a30a560e3c15982c10e8608943b14513855e0afc1f6851289fb0af4157c039006e0abc067438387da0f2a157c4fd0a1600e401e841b082e11640d282af070606f227ec4fd0ed91dde0a781008edb068c29583bb0936107c3b6477585820ad227ec4fd0a260b1c15983ed079607f426b834704aa14923b9c25505651dc620f849a8edf0eb404e829c8e5f1cbc1d844fd8ede0a8c27e476f834614ac1c783b1090a10643b6c039006e033a260c2c30485068e1f084c0833b06740d1476986ba01a2260c4c10a260b343b482ee8ed71d4c114476989820a44289476783c60f2a3b2c47d0931130628e84c10692135c398c1fd079513c60a7833c89830afc39884f1079600dc01d873303fa107426b842f02d6047c26047318e62142c1d2820b05ae0f6a398c3cb077e0f1c21087310ec707ec2784761829e07c23afc35107b11ca601e803b0e51121e24383b08e670afc398c039006e033607980cc8e530bec19642ed810a0bb2144c0df010a0a2219dc30106750b5616a82b2806302040184723858e0aca38ec305001908e616682ee846f08e411b83ca8e270d6c1eb44a38306020c11a81a6893f01f4026449d874a0f8c16683da888f111c113449786c20f5a1b8c37107950bb61768104892b08840d881f6880b060c073840485c70c041a0428785c60a1a1a9c35300d10db60dd87510892089a087c10f025508ce1b683ca813708cc1e5408981a6022404d4489874a0f5a051c08b01450f561ea8191044112061e3844f04510fd61ef871c82670f8c1d282cd07ad02de05b809681370fd404d4019803204ca122c023048911fe391829c88db0eec38943d380821ca2007c037001d0cc61dd83d280570054015402d802a00b2197c3bd06610cb61de832e86570ef419642ad877a0caa121c3bf0559012601b8048817b00e405e401b8036090a04dc0170135026600b8098879f0eec1e742af877e0aba155c3bf05550f461dd83d0888b1224222440f8912103a233c48908d9114624b84948857125c2154419892e1062002c4810009108e2408422889f1144227444188a21102218c45108611086228842088cb119c232441f88ce107a23ec47f08f911de23f847688df11fc2374473894611ca1e3c49f078d126e24e83c6892b12541e3449989360f1a1f9c499078d00161f9800488170e7c1dc415580861cca09dc0430e610086010813a8273008409c413d804204f206dc04302a9028e00f80a28187010406140b581b6007c05a840a885f11fc217475d87da0bba247c2b905bd0f761a8824187c20f7211dc241079208ea209c48f082511560918716884b062c1b3427184e20dca202c087051309c4034405180a20a2420241a3834601a212bc04504ad003e00780488513123c22a8288826710940994407880e01423adc7530459100624b84008eab065c116475388a6112a250c4850eb112461d98487878e121424b8494885311fc214445b892e116a229c489090d01ee03d804c8877128c250875480f301e402643fd89020ff221bc7530765100621d81ba8333124420040338066066221ac06d02be0662206c48108a51026200849108690fd6240840c83370144204819b07ea10da026c03f009911e602a81a68817022c05143fb8816123c1fd4277808a09da219c49708f11096212805107ea1022019c0510866123c202401d803a00ca249c493078d1c4e1c787128eb30e3c1d9411587c20d5c1ec4113822604541c5473b857e1cea3abc39107611d561c787428ea712143a8c49708750fde24383f70896089a3a7c195044d1d261e382e90e9212521dac38f07691d36087800c87a70e5c1e9474b81ea08a2223c4470887128c2214749892e11823a3c0f304511d1607982e68e870eec1e9474187260eca21ec43d04520fdc225473f8942128c21c473d835606f239dc0ef05cd1ce609881c28e6f0a541b9441187360f621fcc3f90821116625184588e6b07cc0fa81b702a90696244843c833f06940cf8068860f002c18347338232062c0aa4731830e0552172c2e50e5f121c2448462821b0e5c10181c28217043408581f68e5b023c04b4275808a09d412b472b812e0c7e005812a820307f40fb40b983fe0f2a03fc05900ca0402017c01d00fe02e40174245848a0c6e18d831f07151ca602181f68e4f0c44392c3c708da122424c410f821a043c1c5472387520a6c390c02304ea091213bc27704ad041e1c2829c8207041c02a81028e3f07f42e2471d87360ee2018c01d00611c6e14e829b075209be13787198046091238bc3b306161c56242846b892e11aa155c2bb05551c4e1d983d109061c4625184a08e1f0ed4386c37b0375) (ReplayFast.packedGroup 6 0x114c19a872f0ece0d2c156837705fe1e5c332476787c21222397c82d0d211926136875d049e19241c787ef068e126c2eb85e101e60b0c39785ca8e1f06c43d146498c9217bc387869684db09b412b470f868e0ef41e3844f07e6114c0d280f3045a218433581b10f460a8c17b870f02b2068a3aec2bd057e211c33a46438722202442e415d8f8a05722e2c3e10ece0f6a0aec86702ba17143ae82bf108e179c32081250c86112415f879d0eaa167a3cec125057e031c0e0843f085e1e742cf475d857e211c34a45c590ce05743ae87dd107e17123eec2b5108e02ec3ee883f0bcd1f761a288648ebb219c0ae85ed068e211c32382b501760ef4431869482bb057415f87dd04b21d74433815d056a0f1438b81250846007c2f18815060606dc3f247dd84b21d74414815d012e0afc3b78617086f0e4c21b4757823e167238bc84b0f91190e23587c888031c5c1bd84008b830ea43ed415d90ce057424d85c1077a1c922e0c3bd0c5e1704423863c8b830fcc22982a30eae190c19a87e30c91126e1a285c082bb0ef412787dd07e6119c3d08847056a02ec1de849b083e0fcc0d280cf0fda07040de85e1070205740d147dd856a02ec1a283470b961f742f7886f108e1782437c2a310d91f761f087dc90db0e3c1d8886b890a10643f6484787da211a136c3ed04da0bba434c78d0381219e0308251056a02fc0fe804504ba007c0ce817490cb0ef4431c49b083e1fb2430c73d0c45217e1d587da90bb0f841208257040209e442dc19507ef0fdc1d942e585ca0ed242cc1b103f10db6101836c8e2b0d1438a87a08e4b1c943d04727824a1c9a386c4410e19215e233844a90ab03cc06648538016036a412c1b103ee209406145c1868e170224ac0c3092a07d22bac1230ae91f763ee83ca88e711cc24147dd874a1f740f183da90a311bc26b474f84021d3a427c4850ea206ec1c08716909b0d243f5484b8f160702424c5250381211e14882ee908b0e6c1eb484383562106420843f0375210617d846f06151fbe1de87ee907f0494410483d824a20ee0d581ba8fa71f4c1e343eb83f60faa41bc059106d20d603380591069021e04381a68a17142c1e3483983f606c410481f2906f0f9c0338835834e09e2419c0f3090120c61a287ee905f080c240443d86f60eca066c2030879011e210844f01e607f408081f101760804066822b008e06540ba482d87220eca415c3ed0e6109e6136827906e520a606082b4904f085c1d383da892b030c24a4825836208540f8482383e203840614821877a0bec1a2881f8e4a0c2a3d7c3bd05f60d143d747e587520e2a14dc7e50535207607980ed0aad206e40183b090230a8c153854e80c320440a5806090330194110406180c20114006808b08fd1cbe151872f05cd20560228814902f0e941c54815811a0032409c08d012d204615a8045003e203e060814b00191f5e3eb822c8eb71d6c1d843d1872e080c1e8406180c2095a14cc39f053120361c28298880310041db443d887a1cf2405c3bb0fdd1f4622883f3090a06943e883b2901309e412b480781e60342402c1a50381200e3e184849003080421d47fd8ffa1a72380c2c30e011ffe39e852504591ff6161868a8ff701dc02847f9858610ea3fbc0f3045a1d4c1d947f5868a18f23f9c4410379036606c80688277068409d47f187e6069439e47ef88a212820d1c3bd0345152607785488fdb03cc06547eb87761f8e1c784868ed70a9c3b547d580261f523bec1830ef91b761f186dc89830aec26041cb874a072a1eac20306610bb607383d480d7037c176400f80d6003a3d3c3e50fc50cd61f087a682ab0cd40aa441187be10423f4c12502d51f9e09184ae8fcb1e7c05a47e3841e1e523f0c1210692135a3efc3a505ae0a623eec2d705691f6e1c587d98606003209dc3ef06e50446088813a8f57053c0b8442387220be43d583b28253100c21181288faf119422647d582be01223e9c44103810c461a4812503821e2c1884783875a1e0a21dc43b0eb110de21b873c8fa30dec0de47cf8ea21cf23e6c3a9053d1f2e21f842902891f2617d834506151ede3db873c8f8f0e1414f47c587de1ea23e1c75103811f061c783ce803f1ef400f47bf857e0b9a00fc01f07520c92200c40109090db60d5836c80471e2c0dd401f8046007c14f47bd8046007c1cf829e8f77080c19882270f73113c25447b7834a118a3dac1fb047d1ece0d887b183fa07ca1a1c30106851c4e1f087128f2b0e9c1ec476b81ea0c863b583b683970b34099849d07c61b743ca82ef016a072c14c826f06420e2a3d7c49908fa0ab228ec1fb0a391eb61f6829105e91eae242846b06111ea60fd83ca8f4f0d5c3d2c3a307ad1e8e1d6838a8f430bec1844787874e083c3c3479f875a0a623cec3490242065c0b6479b840608a2171c04500860b8a3ccc3f3034a06ea174c2c105d11e5e15182bf090d04561d181148e531ca41734795859a0e9414e479388a212141db4791837a110424683b08f1f00fc0218009025605da3c6c30b0f1711bc21f4789808a00fc14882608f0f0f941ed478586320e2a3b2c00902550cae3b2832a8dbb0b3417946cf808a010415c418786a20dca062c6cf018a1b7209cc187022204e23c1c09d0f030a7414f877f84f61c620b2c75108a205940e04117822e04641c5477d8106)) (q (ReplayFast.packedGroup 6 0x1e56390826f04c11d5e1a287ae8e5f0e8c39747058c521c54238837b0fe505be0fe816f030607dc07080688d7b0f142024693801a0304349448985ae12222e2c1af0379090612087570bc1156611d855880470d24011455785b61c4a29cc3ab039d14d61cc879883df07bc2e24023824a008a256c6bd04961c1211dc5570a6a0c8c2ae823b080b048c011423b8aae12b400f8349068a14e42ad830106be0cec3bd83e1066a045412980e70a56067439b418584fe0612107c3a505ba0f6a02ec0e300b903ee0d681bc819b0e3c1a480cc81ef03dc1078795047603ec1ad427584ea101420847c185861f021e7c38f0e29069e18081a686770d3c19d42ab85861c4422c82ab079d1e6e3dc879a82530bbc04282f28057048c08f85b28027004c0af812900d90046008802a816f022c05b402b828200aa362c03b00721b12143c247050d1eae12a82b8856b0b2415a418f831e04f2011c7ab06ee008a3d5c84f0765083615f872881ef03dc106823a8f430af4228423f83fe068411f4237846e03fa010c11300411dee1a8833c8e4f08043934769860213c2252c7cf09491d860fe876086bb0f841ae4629868a1e82211c1fd0f5501b603687d487830e841f481d307710a6614c81658782058c0b28422853311441f98449034a0a64116436587460d941ec409387b2062c31481f50126030a1adc35b0ed106160c2877a8f7f03cc3df4781813e1e0241fc77f053902260448414901f203c1b942a1858e0ad20f9c71905be0a820d3c34f0679017607381f280a7014c02e81a6906f123c15b483580ce20d223cc06308f120d602c81a6904b065c2cc481587560e2c404c1b31011203e02b805906cd20260da800c894f111425347ff811e0e2a381c13102191bee09288688ddb09dc13040cd824a033202ac05700aa0882194c6ed0e060ca437d47ef842e045224ec217093908e61f182388fdb1e7c0b6435d84320d741ec4629843218a40f8428b85260a2c034423f87de08fa011c02306151fae1a483450be91f8e1f083da8fbb0f841ec47bd87c21e522bac3e107951156092857486f3048c22a418983720622155c37905551cfe1ea873f10751ebe09188428f3f10c4238479d8e9614940de479982620c523b3c1250f3109ee14e829f04f60b7a3a2c451094a0f3a1c3c20b070d1cd61dd83bd0d611c9e16083da8ae30e942b84517877a145a38dc0b50e351a7e0cb82268d3318c40f8469383e607d402186308c9f010402181f48c6306dc0dc800c870f07d40f98043070e18c20c0c3bf077a1a2a06dc18101b518c61f2820b0e6a07d4314c18b07b117160f88155071515c61f2820b07b5154608f81ba8a2f0eec1df868c8a1706c410b81f2892b1144211c44904590fde07983d1821203421cec00d036e1f6a14cc15f038109d61ef884484db02ec41c40cd909e1d62011c37b00450066423801880c3200c1db4019803201841d2871304ad018600c80610199057610083f6819b057400c826d04ea0334346869f0d520e742fb83bf05760fcc09281a510761e7c31440cd84ea0eec06687250bea1a9c09283490a161e7c31340cd8f8a0f4414c82a705461544318876f01e603343044299857e0e3c3f582990762122c23284950692108c2ed4495857e1a04211c2c30e890f461dd82750cf2179434982bd024a0d24285879f0c3100664238018834703bc0654019834600621cec5f706921aa2135c41b084206941e3837f037d042620d8421034a0f1c1bf81bc80330ad400c83a50b8903c615f87ec81d7065c3ff401982ba1f1415a801f04a220a4022801904ba00340db80f1003e0ad405d804501d604242e083bb057e09ac353864d0bea1fb41a4877084d70a8c333866d0b9e0d24211424f86921d9a084c3bb057e042435385f502ff0d24393410990da0a62078c0bf03fa0674407817481d7193c3588671057e0a8c43583b680331f1400f863f0d3e1a74349838f0766120c2218711090a1d442358517008a09740068109036e093c34c875d0c3206ac066883b07a20f5408680eb01e2048c135817f0031093e17c8423061a0d2408e824f0bc90a66322884d0b85093e0fe880f02ed05760ae824f04ea0a62136c25707ce1f143988836849f05740d1c2b507ce0f2c0f388290345090609281230ae108ae07680cc834701143de81a3073a1f6a0d1c72105310576423815d04da1f1424a83e107961cc4127833507c2209c39281a3068a0ef43d784510696112412b824104f208040ca883f0e3e179c079822a83470ef42f686950c8e1a8c310834701e60bfc22883f3034611240d2822d02b220ea3cbc6150c76080c3474767824a142a3aec3ab0e5f0c0c1c5467d8d060aec34a449584da057424a87250bd515ce09281230ae512560ae867d00c301843e284948e4b0afc15e867a8cfb1f14136815d04ea0ef434186ab0d2a191c2f682bb05860d1c22884a507aa1e7c3104649805202ca321c1b1104a02340fb418983ee07cc0c480da84db1f141364455824a15ba156c3470bad09b60ae826d055a057422a83e10e620f8441a825688ab11542f5c3bd068a1c9222ac2fb068a0af415f867d071e11542c942ad82ba0ab439883e100c212560fe825d04ae05dc0338065063e125223ec38903e10ab6127875d04da192419a82ad068e126c32185ea855b0ef424c847d07e6) (q (ReplayFast.packedGroup 6 0x19415f87310d32197a032c1cb07c20194317862d01de0a9c106816386920f2c0fe85ba80cb072c1f080ed074a019439883da80cb03b405283e10cbe01941eb820d08c20c8420c8751040203c406881bd0176058c0d482da841b0894106848705820e441c9849687b70e941ed834908c6172434482010ed50f6e1f0822508a212042428201105a04541ed86610582170a1ebc75b0fae0e4416083350cc90b6e3d885ca815b02b41eb40658cd2204432f405980b2019407f423585b601a20c2c3e5046a061234cc0230b911a4e09285d08ce3082c06cc1150649007e00f80d8815b007c0564239803e08e232ec01f0e25196600f874c830b007c0c244a9803e12a211bc01f046d194e00f87d88b83007c2e04271803e09c2157c01f055d05be00f816e8c63007c40a4607803e1a4a07bc01f01ed09d600f82748c03007c34c435b803e0d6a145c01f0515173e00f8630873b007c1ce4587803e1f6a295c01f0a55149e00f87788a07007c3be419d803e0672144c01f0511067e00f819e80d3007c034400d803e003227cc6030fde198224bc3e1066a209c30343dd81da08b215ac3c309e1089e164822707ba1dec0f682b488fb0a4442382f500f61bb2231c349068a173a225c351026508961de83bb044a19c41df865d0a060442223c38903620bb419e4445803e1eac060825503da08da0c8c14f08fa0642199c11503c307840d3422785920e141598333044d044600f87ab018204421e1c01f0e3908961128375803e0b5c41482b3074a1b3c3ef839d0e41089e1648526844b0efc1de865907c2125c22386530ee218ac1e183750896118c113819506e60a042228201044a0ba617483dc888b0dd422583bf088e194c3b887470c550dd61df849706fe0dd422984450766196c20883230402085c2c386570e721802113c3bf077a19643b8862b0e06089a24bc3bf077a0d4432c4447874a0f8c1df83bd0cb213e422382d1092d13e610c836307b1111e00f83bf0eea196c1f187710c560ef432c84f906fe0dd41a8847f0646161c10082170436195c300806902620a5c0e18195088d1dd600f83e3077e1dc431583bd0cb213e41ba835108fe080410d806910b60a5a3b8c3a5077e1da41de86590edb082c23f476985ae15c23afc35f0f4901c616483e305e50046038801087f70e4c1fd46d7807a00e436b421f82a607da107c21f041d036602080d88ebb1a0c16186948d9300dc01e86c88ea707f40f842ef87ce02de19180b681bf0bd406f82ee815b0f8c0564297852e0dca3a5c305029a0cf23a1c0c303f11ca617c8123061908e618284a8820f08e4083418587b206141ed426b84d60342393c0f1057e1dc2185c349032e0484185471b809a098238cc7eb0bda0d1c353439f86a20f5a0ffc39505861d0a05bc39f03fe102c05b883e8c930a94324427d874a09f438c4435829a069a204c06d081210d2389c809001a0c143d1446188c2112407a874b0e4e0b9a381c2010d111b761e482ef05ea0b0436e44a5894a0f5236ec0e90f351b16167883282e700fc0b9463f84521d4c3ac42398efe1f1a056c3db047202b436e45c3854e1ca22adc3af0649152e3fa863e83ff0e7c0ff840a85370a6c31f80ed0ab514d61d4839f0649132e05d877484fb0b6c13e44a9812a0032056c085015911fe1f0875e88ef00dc3624429877620ba049c21901250e1e1a487e8854307ec1c3427783661d720c6c2b104ed04f60c6813c853703bc079854a84e70d5c3d3426981e61e6a11ec7e110ae1d5208dc135023502b613980ac83ff02dc14f41c583fe0fbc11e41bf868a0d242e140b58d9e0b1c1508723011a1db412c847f05e202d414d81b110be1c820cdc2ef0e360bca0a1c56d095216b40d584cb099a1c4c21f8439085211dc22183230b96173409182f902620e640df81430a6a0c5c0e281c302f601c41a5826901aa08040cd84110e06174a39bc15302351c4e254873d0b5912a6254870e8d1b0e840e983e7077112a617b856d0c1e172a133c2670ff50c3e161873a8163109c0a24017869204942358751061d005600b801501610ed6254874285cb0a8c1da42c583a6102a11bc71d0681020e041823685070a8c14182c505c90fc61f887a88d130d4433bc3a50fb9183e091868d0381166e1d1839b0649155e18280dc86171fb418540e781ce0452282c14f03fa05da1a9c34f0ed109c61aa8352843b1c4c2cd83910cee045438985930e261e1433a83930e26183c2cd821f043a141400f8689071a0d242ea83e10aae067439b82708f0b1c4c20286748e27166c34481328b370e3c1bd83770d0a166c09181bb0d1b1e2c18646898e260e3c1c88689069e1a341c78685071e166c1a2837b02462102389c3570e25095e12b82608e270e4433b839107261274309423d834208f21fdc1ab0f2106460a7834082230034182815301bb09541a040ad8322037204cc08d0185004604c83fb002101be3d8811103f100b603780ad0059154618e87848a4b1a7c292855084e30f84034835b04e21c4a080c1fd02010abe40482ae9067028414ec3ad0539083e1f0820e8203040407081f08fe703e417947d781ea1f5c17347d5800e025a3cdc79b07a9017e02f805b008a010441b4343808a010c1a147cf857e20ca3e5c0f309291ebe0218041042e21623ccc04500860d020dfc7cb037d) (ReplayFast.packedGroup 6 0x77404d8538831f146c25480950246063c30d87570c1e1a7417c83110d3610d42f3418f8a36197438b869c827b04f40c7841084eb0dac13a419f866e0d9a049c19f012509961a6834704c909de13b8782867f07bc1618654867b07f428542af80ca18d213bc2770951028605082ae861306c43b0417386e20982021c04302e50a4e19e81530019094e1a48308843307f40a78505009600fc2e7833301c208641b08253067d03de0fe814f0846141401f85cf06660a4c07b43938f8a01441d78393088b0d4c1924401829e07f43b0840103e910e62e7843883e3053c0f843938f8a01441d78393064a101e1f0875f022a101c10d43938726008c21b85b887271f141c98461019a11143e283b30916119421b85b10b5a16ac2d782a305861efa222c05100be04421c9c38f07261112230c7c500a20fb41e5855b088f069c0f2821a888b008c2dc419184aa11140c84443857a0afc2ea444181e618fa0c3c3e1030d0c0e0db830288731d843a7842282d704840b5423b842e08ea209c3010c610c0e182873682370c0c08d417d83d205f20b2c3c502c9101e0f58446880301042e740f780fa03da1edc7a7074e07ec28e817d107104ce1af8132838b074410481c4856f010402282b684f71e0c109427180321c8a11dc3a708fd016602c823a823706cc08d40fd875a027413d40f981f203f413843658bca0d142f04363904a17721b0c36306c201a2108c3e504220d92184c121103d0bc634a80f30c8d0b9e15f869c85af09c419e42cf85f20c52165c413017908861dd83bf0d1d07c60f8822101c307c407081f685371934101862681bf037c07f82f48527019c40c426587761d12077c0ef01da1902124c55d01e6153211dc2cb05e1086e18087e483331afc38482490e0d051e213814681af11cc1d94073878a1d540cb807280ef194c318406d874e1f8a030c5590abd014621b805100c220ac1844061886e014430c85ff00c20a8c304406181e60afc27484eb076e0c84245848d08ca113c17587bf045a099403b80d702f6101c0cc806080a301b402884370e0a139c05686230eb21214235823a809b01ec026829305e901b621b8051077a1f4441582ce80a3014421b870505ad014621b805100da17ac30b406d854601b41a2860480db019414d4051886e0ef402883b7090a122c20c84650f260d1416785fd09ce185c25481fd05ce086a030c3b7090a1064030806d01a10ace00c82b287af010c01f8176879f0fb405a847c860f0fb423e42e78f7e132c07842d383fa0f4c254821b836e052c0fb810101310146028821b086e15141548608843710dc16980510a821c541c8838f0a86151c0e5821b0a7d0b4e02882a7055210dc30181cb0c0a0f3c306429b901617ac31142978582211a028c05107f615142be829b0bfd05b63a880c7824620ea039c0c7023e05b2028c3fb00a21504039853080a30fec028829685370edc246844f09160fe4242875101da0f740a0c14103810a5e1db84850ea20a5c01581c0852f15ec011856a82830504059405190560fec16983b7091a113c245846507f20a5c1e28345053615ec27184e50c2e0b9c190822d05d6035c0bd826500a10a5e1de879305ae01cc14b857885a70fec2bb85fd00e70bec1a2812308010146059864900e6014214bc2bf0f2508ee31480b5047508d61838816842b0b7411a409383a2024a037c21500dd0a1e1f182d2815b0e94056426787da0a5a03ac075050d093e362824e832307f40c841ef80ca19aa0f6c0390d9105f60f681ee808f0afc023416f82fa099a07bc03f02dd024e1f780f680c7018c04943518d9e181a143c263050d0cce32786008613187c01185b485fb0bf4184429b85360d1440e85490a950cae36785c084770af4308421b85460aa411d42198436086429342e984320d9216dc3c902e10b5e15f861685a30e4c1c8861c817f02fc15c418981820622167c2cf0b660d142da42cf868e0d2430f42cd837e126c32242c7868e1aa213fc2c7033509ae23185cb068e199a127c2cf0335043621c8443021908be16b82b2813708bc04d4213812e0eb43c041df852a0a34034416386961ef207ac2a707621234227848b08ca03d415f873b05d61d6c114826500ee035c0bd805082b3053c10087528257084c10a806881cb04ac0b840e38f0e09fc3d340ad859a0f8c05640d987760ef435440b7857a171a037c1b101ca038c03781ce80cb01941f080b680cb1f14032866901b215d41a481fd0ba103660328669044a072c33182bf078e1264220846f041a1744349883d0c160e9c10b847f0f9219ba032c3e100ca18bc0b1806505b618ba032c159078a15d40fe80650692118c267835101b217240ef83330b99077e079835107c20e4441687f7091612340ca8465089e0dcc3a3828104020ba2032c1590aea07f403284fb0a9e172c1a3866706a219dc0ef83250e5e12a206cc3e10522211c17a837305a2140c06c415983960564106826b080a093c15f8588849f1014112824f0f9e080408a858c849f08942e4824f09f109ae11283910d32056e15f849082b3072c112865f041a172c15f80f30f9e125410081150d1219dc332866706960bfc195815b02b209aa169c2d30fe50b6e202858080cb08940e580650cd218cc33180ed057e08342e8869306920a64135420d87c21cc2032c1cb07c2)))) (q (q (ReplayFast.packedGroup 6 0xe1c25f402b8962026c1f48039006e0bcc160802b019e12ea015c02b094a131207fc039006e032420d81a501ea03bc258883d097d03d608f8197006e00ec0b38805085903be0778125023e12fa077c09b0646036c096809b074200e401e8037007605a407786cd0da61b0c09c86cb02fa1b5418987210da103be06d812d01de00e401e825d10261b7a077c68d0135033e15e80ce81b707f4289809b8f8a13d401c803d0136146415f8733082e108422c80010a1a0efc07784c10486136c29782c101b60f841d2839f0a59026e04d80010a19026e1f68039006e0af407a809b08b903d615e87c5007200f412182c105e6093c0cd81290ede03fa077c039007a1304106852e81b70d1c1e340c5806e00ec0b5409b8842033a03bc3ad021e030404e81fd07ae0eb414f829d0efe026c03b40c18136025a05fc1b10f460c140fe83d30eee12a4409409f81de092204dc007013e0eb40da829f0636084a048c2f904a501a61ad806907b2060c1b9408583561cfc10187bb027e070a003c00b000e12a203fc43d0375019e17c80c702461e3202ec2bf02be05841fb405785de012e3e2858f00ca164402b804b1056162202bc56d019a007a025c2e10b1e162425c8065003e16441c9804b054e14cc1d6876f0f0612a404e82c1036604d440081ce809701942c88759091611941c7801f072616242c084b5096e1efc07a82c10ede14ca00fc01f0c0a1f1431781ef00ae197c025838280af000400f86050f8a18bc02e81ee80970a4436e401f8f8a18bc00f85cb009619a42c5819707ce0b142a7811f03b1012e000865503de007c27d82bd10160434135401f803e1f14317401f803e13ec032822300d619a40288353029e20ac03f804b0eee040402b806706aa0b5c3a58385056a0cdc04881f280ff088c00f806b0cd201440f7860504060e2414384f080d707f4289405d867e09a200fc1fd0a2606c4334805d02b2007a02fc31f018501760f78669071e0ecc00f84850906080422d87110f6602ec39883ed0cbe01740f7880b0576000432a405d8cce07bc1e280010caa0cfc12183270f81007e0f7846d0696007c317805d1056197a02ec44103dd007e1f781a1041220e428e81c502761ed40a48085003e0a3c03f404b83fa07c2018c123032e005c0a3402b844e0b241384021813616da000c00107da0f8402f804b0792044401085cf07ce0cac192402180160622000c001009604b200cc02b0ad604942bd40018096017408b80010f8a0064028806a8033017408b80210032063402582c110b2080410b8031087601ae1778330806311542d1811f0bdd000602e8117009600841288019031a01ac42c86cf05de04ac14a81b1048a0c941d5855106e600c425180bf0dca1bf437c86b900021bfa05fc1c7053d01ae05f805d022e008400c818d0f8a030403582ef03ae031437240c180ba045c0108019031a1f1436780c109120dcc3e2804b01b601543b140db80ba045c0108019031a1b3c0a240bf80ba045c0108019031a012c12d80bf01b6127c1b940db8f8a1b3c060c2ed028902fe010825b00ba045c00c818d04a21b3c0d88859042e04ac06d807d07560e2c18c837280431b3c05f805d022e012c0858291052a077c01083cb03f6041417481fb06b20ae40f180c1026e0dbc0c940c186b20c8c02881d706621b9437b83290536052a010c2b90042079c1e5402180ba042c0ef853505720da41b783250a26078c0c980210572144c0f180c102aa07340e9809682ab07241dc410b845e098402e804b022e1c6c03e837302160ae4060831d0796079c2c341178d9e1eac2ab83368217098438d80db80fa203a04dc09b0c4101761e581e500ba0954025810b01b614d408b410b84aa0944085825906e5042e0aa85510716166c212405d879607a415c404b83fa0f2c0fe804b00ba0f841f6805f017e042c0ce817102e60ea4087417383fa144c192414b8ca203cc350410b80ba0b52025c05d07c20fb402f8173017e012c0a482d500d101760fe83cb04a205d4022805d05b2067202ec05d02ea0ac402281fd0296042c006414b85b6052c006405d82ea0944158804503fa002c0dc835100ba07dc295819d00960c7c0bc4175856e0644159417383fa02fc130817302ea077a086c41304f5035e10b81b10e8501d61c880d7062900b6126826f0de5006e0d5810d0e790006131824b00ea115c20683fd003600040164287869611b2050c05b014103c60d887b3067a1ddc10087350f9d01c603886a3105601c40fe87c5050e1abc32585290d3603c41a286ad029e064434382c304d2190c31240f18f8a192c34d80f3057e01c414386af07760f1c3e784290842080431287b3017603c2143c20d00e1054614c83d080e316942f887c50c9614a40cb834d0eaa1a7c1ee80e901e608042b2869b06c21abc1f1828700e20bd404c84a9051605440a243618f8a192c2f88197069a0f742b2811f06da1e0c312434d8be2047c4244175829205d219bc0c100190cc62b982c78b42047c2f64247858e17ba0fcc3c70e1a12420e1c3970386129c19841dd8356080c3ce41d990920f720ccc199095a093412386ba831f1adc378824b0de905162e781f8824300fc0228260813704842bf408f8d2a167c0c786630b3e1574014801d0d2a048c3e18427028a04bc39580970d72022c047832503b2) (ReplayFast.packedGroup 6 0x16cc2bd81970896185c20382d10fed00ae106812c80170c140058153036e018406e8822804b0c140058292803300940fe801910061d62012c051071e17f403080250b66053c07281f5032a0572012c57b075e075c1e685fd02ae065c08f8001025a1844377838308f220d430b82df0e01007e020804500b6123a001c02b006e13fc00182bd0cae007c088866d004a1c5a001c00300ae0fa401b8225003e05fc39885cc80af00dc001802b003e015c1a4806b0b99015e00f8063044a015c09182bf0fa5018e01b80030646198201bc00307ce1cc401b801f044a015c04881430005012e098801a806f00dc00183e70e62000405b403780ae007c3f084710862113c00183eb00e60af4000862a80570c8c001c01f0056000c11283930072114c01b83f300ee118a01bc037000500ae00f80030726000c0158445099e043201bc6bd009500ae011801e80071f14000865b044a007c00185d1069200da001c82b00c618cc0d880010cb614041128663057603cc0348065003e19cc161802b0cde0d1407887cf078e124c3a480bb040e113c1558003045900ae1a9802b072a01c2034c5d10cc6000432d82bb044a05fc00f40638f8a182c03181fd00ca19cc000865b0c66015c04282c30706198a031c60b00ca19cc2e887c50c66080c0d58525009501860db821e80a714ec1a385608067014c106803280a701841d183e506be0d0c0c2875f0422014a030c32507361db2029c289030d011e1df87a08077062c13c819e807300ec1d983910eb200e402980470d49014e1718412807300e403b83ce808f0ecc1c88759004601dc2f9403b839600e601d80650076083c01c827301c60ecc1c883b70eb20a8c15485150126018201cc039007701dc1db875900760a8c00f80230ba500ee34b80230bd100e61db803900ee0ecc01d839106f6011c2f08691022a0804292859c808f008c3f785e280770edc3ac8077007618f401185be80770a8c157403387ca0e940fd85710542082c3b4806305ba030c42983328007000c0b7400580060012016c003006500960918056803b0834096832306f200741e683eb041a014c23c8835008e00b413a83df073601a40408198803b08341bc8025003a0d2442584d6803b00ec1e6820d00ea15bc1bc812d008e0fd40e985370052007435f4075879a011c1fa81d30a6e0a940e585d480770f34106856f06f204b401282f9008e0c8c09e85af02da0e6401d813108ea0c5c12586ea805b0f7c13e402586460fac10683cd008e18e42ec8125025a165c0188197004a1bd4016818e80bf039c19a404f88160fac0ea404780ca00d201ec67b0f9618ea01dc13102da048c058403585de1a3c3428393062201dc2ef401180221f142a6401180220fb4398803a802300d42b38563068a00042aa83bf057a0f1c22782230aba027c008822d02f60f1c21087d3100e048c204403b8ac600d42b3853d068e00042aa83bf006f049415e87d2806b00042aa82bd077e088c01a853d02fe158a01ac353041a100441580710ad208042ae80110f7207fa015c761029e080402383b48023153404f8228800700d40158003090a026c1d983770eb200dc00885230616131201cc2a300c900d60158003090a0ecc1c88169076e1d64062803509be04cc26982a3099900d603b8003090a00ac3a080da802303140158003090a20b40b483a3060211fc0d381eb0fc9000e00880c5017e000c08e8011018a026c111821901ed000e001875100fe00aa008c419000600d401580110046031c04d4035818a0e0c01a844702d100d6416802a8023026c39984d28007017c096875100be033c01a80c50076054c00681ab0006013c01c803d011a022c0e0807500f601e424f80e10db61b5c35a86e3014e0042070c0c506721ffc1d680da80eb00d40628153001a0234254809b044600ac1d78039006e07b436383390e1e076a01dc1ab070200d401d825d08ee0234006807501b500ee0628035007200f401d86e1068202341e140db80560e4c27240758056031401a800b06060c1408d8293025e05a41a58074819f1d440de40c78e66144202fc09b091a113c3a880c5006a10e406281fd006a06440a7811d037606a43bb80e100bd031606280c7085611ec2338628818f0314015809b04460144011807709b1031628f80c70056033c23d84530189033e015809b0446014406782f70e1d033e01580c7007a00ec19683470a4613542508039007a116c0fe80010a0e13041c18510818f033c0b480c7090a10cc015809b0446014401e803b0a3e0bfc10b8163065d033e015809b04461fbc02840c78056026c111805107660e443f78168818b1d64291409b8f8a00ac04d80c709920314279823b09ee033427740c5818e1324062800109da0af41df802b068e07e2063c0770135031627781230965026e015839309dd00ae04d802b0f8a12cc06d84c9018e0c8c2778169018a1e7c3f040c780561f1406d84c9069213ba015c02b01b6033c269873301e6106c20780c7095612bc32484cc818f036c01584af01b600ac04d83e7018e0b1426340c781b600ac06784d30e66106c0d280c709a9033e01580db0136135406784ab0782131c19184af02d2031c21f846f0e51033e01580db09aa00e401b80ed0192106c0d287e7038100ae01b803b01de03d407f80e901e612f4015841d085e)) (q (ReplayFast.packedGroup 6 0x7c4064007800e12a40a98236802f005c1eb814d047205dc12e83408037006c003812105de14d41ce8324802b049400a401b8f8a006a011c2ef008d006e17780110032076c04b808b0db21c2c05580a90d8200bc373401980321a34060401980ee1c3c17b8019003609dc060401980060d2437d401580020052002c1230005000600080b5057a0012000c0010071002e177800b0649005e2f58008802b1fc400b400b87c21cc408a80150306002c1ab83e10aea08c441a80870912078412b401587c20d5c191800300be0dcc1468115052a14ac0d3800905f60ef40e5801503be00d43b280290d9e010c002801b0576094a00ac3a306b9002e1d1805f06ae0f8401f800b06e60d740ef400b807e045419a818300fa0852004c0091056002c03b80308013008c004803d000600640bf400b805a1f140198009002a09a400080408007000c005401180060042010c0030041012e001809e8093000c038404780060cc2022c003011d010600187fc807b000c39a403980061c9201bc0030e3d00d6001851a8067000c32640318006189a016c0030d3900ae00185a88053000c26140278006179a011c0030be9007600185f88037000c26e4017800616da00ac0030d61004e0018584801b000c2bf40098006169c00580090c9a0f940068003001219341058115006601c411f806707b6189a006c00301721c62004c003001a1a740798009042e0454038820d0bea002c11e85a6801b1274004c0030c4e072c173820d000617d400181ab00161c640048125107a0df43c64003875e0c9400b81b10436000c00c8013002a007400b40038032004c00a880b0002000c0098759090a1d440e083070481000e002801700061d642458465001a0b843fc801b05860a8c10080530f7e03f416681d10141006615e8018803b00e4229800d01b2091c1f94013801a01dc009400d872601dc3e2800c80330004002400d872603041c981b1001a086c3c1400d800600041838005077e0e4c01c848b08ca1214011844308a20d940df8345001a03cc15184fd0bed002e00080190c8e00ac35583bb000a002c00882bd003a1a54014802700ee000c31087b70035002e015800b003b00641f88646803300b42f68001000a088c00c82f1004e011c00e4019803200b6015800104461aac415875d05e21e6c03b86208057148405683750ce20bc400283bf0cfa191c10685ed004e0542014c7f10212188413681a2803b112400e40278d2a17b43e2864705e20f140b288070836107c0d2844d03820174116401d8eaa1682005c6ab0eba009c310800b003a117c38883d50f8a191a005c6ab004e18841cb867d0eba1a5429085ed0952001c0db85c110aa01c4323826503f6002c353402781fa1dbc1d6809d0e1e01bc1808106803b1aac34a80050a42000c00d856305a606dc254401b854a0c3a00cc5a1058e21242f6875501d21eb200bc39300271f1400984370bf9004e00980158f8a0032009c43700061f1431180510026185c15182e50916119407987bf09fa0b043b9800480271f141f6827f049e026400c400f854a000a004c3490ecd00160158005039600d2002c02b0012003c341800507821844191867f0b2a04c400d8014801f002400782ef0b31003e00780090a1e0014009802a801f048c00a800500560f0400e8323006a003c30982970e7d003e01580050782003c03384e1002500560078005001200ac3e2863b078217ec19186370c72019c2c1400f800a00ac3e2800f002a0f0400b83490c6e18443d6859501d203aa00bc00f0056001400a83c10f8a175c2d785bd003a0c8c01a85d9009615ba00ac0090bba0d24341400f905600aa002c00500120bbc00840098056002400787890951003e00a83930072121400b802b000a003a004c015072600e4242801700560014004800f905614da004c009001e00aa00ac02b000a14242a980138952003e41583070f5a03e40124005800600ac415802d000a1a0c3e2863b0bba16640148030800b00ac170821d0552001400780ed10360c843ad83b107f61e44242848b035a06bc20c875107f20504057801301aa00dc064400f8f8a18da002c2a900561f141c98039090a122c23584190ea2005c3e183f90b8a03ec093800501da20ac2de4005802a02cc0578027001e001417e83c501a2032c02480d305960ffa007c403082a003c06480d3017900de04480bc805b00ac1f480a50182013a015c2ef0f8a00ac31d86370082008c03b85bc805700ac33d802d0cf219d41a284050b2500b6015867b0cea010401185d5029e07f4321402b80561f1401681810d061a2c1a28725007a0d8c3e283450f9e07f42ba879701e202ec393402d80561a0c01685dd006e083401a403780ee215430a402d80561c943e28349005a209401e402d824a0d243e2837f044206ec203843f10a201c2015c02b0f8a003401a8041071e0eec0d88039091a113c245846507f212143a882bf01e61d1c0ad87f70402081410383090436000c3c182a305060bac142803709a214dc324802c806f05840e0402b8f8a003415f8517006a1f140288039090a1144022802b006d01163e2807700a1010621b83930c2100de2ed80cd0d0100ae1e283bb10620ab2006c02b074e08ec10b806d00de045400087af036208d438780d702320032015c437072601442fe802b0432) (q (ReplayFast.packedGroup 3 0x14d432c40059056000e096800185de00140008003000e0a0400580231042002409084a9004a0c0c1a5834f025e044c024838d05f20b3c234830c80170bbc0028003000207f41eb8017095100163e282ef000e0a0400c81db001a040c02586e505de006400580050021003e1778045001e1ba2006c019001620ac1f6824f009a1f54396805905ea037c051881304c20914041805504ce05143e6803a800b0014015800d0456004a003c2ef0f8a006c001801900160a4400380110206076c02586b30dca08cc0fe8021002a0d2401b802703ba0072003c28d0522002c17780010006097c12c85eb00120cec3ca80070f32) (ReplayFast.packedGroup 0 0x1f1417780010022001400c81db0206012c0074001800607f400080950f1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13095 : (runProg 6 (evenMask 217) (s13095,get4 s13095 0) p13095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h84 h90 h93 h102 h106 h107 h108 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u110 := (R u126 (R u106 (R u102 Z2391 102) 106) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s13095 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1553,Z3373,(R Z5446 u100 100)⟩,⟨(R u71 Z366 71),Z2030,Z3854,(R Z5824 u114 114)⟩,⟨(R Z806 u78 78),(R u121 Z2544 121),(R Z4505 u100 100),(R Z7528 u28 28)⟩,⟨(R u71 Z1158 71),(R u57 Z2946 57),(R (R Z5115 u84 84) u100 100),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1604,Z3458,(R Z5497 u114 114)⟩,⟨(R u107 Z538 107),(R u107 (R Z2241 u105 105) 107),Z3880,Z5852⟩,⟨Z877,Z2651,(R Z4688 u114 114),Z877⟩,⟨(R u120 Z1223 120),(R u121 Z3048 121),(R (R Z5181 u84 84) u114 114),(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1657,Z3570,Z5636⟩,⟨(R u93 Z644 93),Z2401,(R Z4171 u84 84),(R Z6843 u28 28)⟩,⟨Z982,(R (R Z2770 u118 118) u125 125),(R Z4807 u114 114),Z982⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R u62 Z3181 62),(R Z5241 u114 114),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R u102 Z1974 102) u110 110) u118 118),Z3759,(R Z5688 u100 100)⟩,⟨(R u71 Z745 71),Z2454,Z4340,Z7337⟩,⟨Z1089,Z2865,(R Z4890 u114 114),Z1089⟩,⟨(R u93 Z1475 93),(R u126 (R u120 Z3292 120) 126),(R Z5292 u114 114),(R u93 Z1475 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u93 Z1580 93),Z3388,(R Z5450 u100 100)⟩,⟨(R u1 Z398 1),(R (R Z2053 u38 38) u56 56),Z3861,Z5831⟩,⟨Z811,(R (R (R Z2581 u34 34) u52 52) u58 58),(R Z4628 u114 114),(R Z7557 u108 108)⟩,⟨(R u71 Z1169 71),(R u121 Z2962 121),(R (R Z5131 u84 84) u100 100),(R u71 Z1169 71)⟩⟩,⟨⟨Z161,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3512,Z5505⟩,⟨Z553,Z2262,Z3886,(R Z5859 u114 114)⟩,⟨Z887,Z2735,Z4704,Z887⟩,⟨Z1235,(R u121 (R u107 Z3058 107) 121),(R Z5192 u84 84),Z1235⟩⟩,⟨⟨(R Z270 u38 38),Z1825,Z3615,(R Z5642 u114 114)⟩,⟨(R (R u14 (R Z673 u10 10) 14) u30 30),Z2430,Z4203,Z6926⟩,⟨(R u93 Z1051 93),(R u62 Z2790 62),(R Z4832 u114 114),(R u93 Z1051 93)⟩,⟨Z1375,(R u126 Z3203 126),(R Z5251 u100 100),Z1375⟩⟩,⟨⟨(R u71 Z333 71),(R u7 Z1996 7),Z3775,(R (R Z5696 u100 100) u114 114)⟩,⟨Z758,(R Z2478 u64 64),Z4353,(R (R Z7449 u28 28) u108 108)⟩,⟨(R Z1100 u30 30),(R u120 (R u116 Z2910 116) 120),Z4903,(R Z1100 u30 30)⟩,⟨(R u93 Z1481 93),(R u126 Z3302 126),Z5297,(R u93 Z1481 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1588,Z3437,(R Z5482 u114 114)⟩,⟨(R u65 Z424 65),(R u120 (R u102 Z2070 102) 120),Z3868,(R Z5838 u114 114)⟩,⟨(R u65 Z849 65),(R (R (R Z2586 u34 34) u52 52) u58 58),(R Z4651 u114 114),(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),(R u57 Z3020 57),(R (R Z5137 u84 84) u100 100),(R u71 Z1175 71)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z1634,Z3534,(R Z5594 u100 100)⟩,⟨(R Z571 u28 28),Z2336,(R Z4131 u84 84),Z5871⟩,⟨Z926,Z2745,(R Z4753 u84 84),Z926⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5215,(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R u102 Z1899 102),Z3620,Z5652⟩,⟨(R (R u14 (R Z678 u10 10) 14) u30 30),Z2435,Z4221,Z6952⟩,⟨(R u93 Z1060 93),(R u120 Z2853 120),(R Z4845 u100 100),(R u93 Z1060 93)⟩,⟨Z1426,(R Z3233 u64 64),(R Z5256 u100 100),Z1426⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2012 71),Z3783,(R Z5704 u100 100)⟩,⟨(R u14 Z772 14),(R (R Z2502 u108 108) u110 110),Z4451,Z7515⟩,⟨(R Z1124 u118 118),(R u120 Z2924 120),(R Z5066 u84 84),(R Z1124 u118 118)⟩,⟨(R (R u93 Z1495 93) u125 125),(R u126 Z3306 126),Z5305,(R (R u93 Z1495 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u93 Z1594 93),Z3452,Z5490⟩,⟨Z514,(R (R u107 (R Z2236 u105 105) 107) u108 108),Z3876,Z5843⟩,⟨(R u65 Z856 65),(R u116 Z2640 116),Z4667,(R u65 Z856 65)⟩,⟨(R Z1205 u56 56),(R u57 Z3033 57),(R Z5170 u84 84),(R Z1205 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1652,Z3563,Z5627⟩,⟨(R u74 Z583 74),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z4144 u84 84) u100 100),(R Z6796 u28 28)⟩,⟨(R Z966 u84 84),Z2764,Z4777,(R Z966 u84 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z3120 u108 108) u122 122),Z5221,(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R u102 (R u98 Z1951 98) 102),Z3733,(R Z5683 u100 100)⟩,⟨(R u71 Z733 71),(R u107 Z2440 107),Z4239,(R Z7252 u28 28)⟩,⟨Z1077,(R u120 Z2858 120),Z4884,Z1077⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z3259 u125 125),Z5287,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z2019 71),Z3803,Z5819⟩,⟨Z791,(R u57 Z2509 57),(R Z4484 u100 100),(R Z7524 u28 28)⟩,⟨(R Z1128 u118 118),(R u57 Z2940 57),(R Z5095 u84 84),(R Z1128 u118 118)⟩,⟨(R (R u93 Z1499 93) u125 125),Z3337,Z5312,(R (R u93 Z1499 93) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1560,Z3375,(R Z5447 u100 100)⟩,⟨(R u71 Z368 71),Z2035,Z3858,(R Z5826 u114 114)⟩,⟨(R Z807 u78 78),(R u121 Z2548 121),(R Z4512 u100 100),(R Z7530 u28 28)⟩,⟨(R u71 Z1163 71),(R u57 Z2947 57),(R Z5119 u84 84),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1606,Z3491,(R Z5498 u114 114)⟩,⟨Z540,Z2259,Z3881,(R Z5855 u114 114)⟩,⟨(R u26 Z879 26),(R u120 (R u116 Z2697 116) 120),(R Z4691 u114 114),(R u26 Z879 26)⟩,⟨(R u120 Z1224 120),(R u121 Z3055 121),(R (R Z5182 u84 84) u114 114),(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1787 u43 43),Z3572,(R Z5638 u114 114)⟩,⟨(R Z647 u78 78),Z2404,(R Z4184 u84 84),Z6918⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2771 u125 125),Z4808,(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1363 u28 28),(R u62 Z3182 62),Z5243,(R Z1363 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1984 7),Z3760,(R Z5691 u100 100)⟩,⟨(R u71 Z746 71),Z2472,(R Z4345 u114 114),Z7347⟩,⟨Z1092,Z2866,(R Z4892 u114 114),Z1092⟩,⟨(R u93 Z1476 93),(R u126 Z3293 126),Z5293,(R u93 Z1476 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1583 93),Z3422,(R Z5452 u100 100)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u102 Z2058 102),Z3863,Z5833⟩,⟨(R u65 Z843 65),(R (R Z2582 u52 52) u58 58),Z4631,(R (R Z7759 u28 28) u108 108)⟩,⟨(R u71 Z1171 71),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u71 Z1171 71)⟩⟩,⟨⟨Z162,(R (R Z1630 u30 30) u64 64),Z3528,(R Z5590 u100 100)⟩,⟨Z555,Z2318,Z3983,(R Z5862 u114 114)⟩,⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),Z2740,Z4707,(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 Z3059 121),Z5209,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u102 Z289 102),Z1827,Z3616,Z5645⟩,⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R u107 Z2432 107),(R Z4205 u100 100),Z6946⟩,⟨(R u93 Z1054 93),Z2825,Z4834,(R u93 Z1054 93)⟩,⟨Z1379,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z5252 u100 100) u114 114),Z1379⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1997 7),Z3776,(R (R Z5697 u100 100) u114 114)⟩,⟨(R u14 Z761 14),(R Z2480 u64 64),Z4355,(R Z7497 u108 108)⟩,⟨(R Z1101 u30 30),(R u120 Z2914 120),(R Z5058 u84 84),(R Z1101 u30 30)⟩,⟨(R u93 Z1484 93),(R u126 Z3303 126),(R Z5298 u114 114),(R u93 Z1484 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1590 93),Z3441,Z5483⟩,⟨(R u65 Z430 65),(R u102 Z2071 102),Z3873,(R Z5839 u114 114)⟩,⟨(R u65 Z851 65),Z2632,Z4655,(R u65 Z851 65)⟩,⟨Z1177,(R u57 Z3022 57),(R Z5165 u84 84),Z1177⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z1639,Z3545,(R Z5596 u100 100)⟩,⟨(R (R Z572 u10 10) u28 28),(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z4139 u84 84),(R Z6311 u28 28)⟩,⟨Z940,Z2757,(R (R Z4756 u84 84) u100 100),Z940⟩,⟨(R u121 Z1276 121),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5216 u114 114),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z318 71),(R u102 Z1900 102),Z3645,(R Z5680 u100 100)⟩,⟨(R u7 Z716 7),Z2437,Z4227,Z6953⟩,⟨(R u93 Z1067 93),(R u120 Z2854 120),(R Z4877 u114 114),(R u93 Z1067 93)⟩,⟨Z1430,(R Z3234 u64 64),(R Z5257 u100 100),Z1430⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z2013 71),Z3784,(R Z5707 u100 100)⟩,⟨(R u14 Z774 14),(R (R Z2503 u108 108) u110 110),Z4455,Z7517⟩,⟨(R Z1125 u118 118),(R u120 (R Z2928 u118 118) 120),(R Z5071 u84 84),(R Z1125 u118 118)⟩,⟨(R (R u93 Z1496 93) u125 125),Z3321,Z5306,(R (R u93 Z1496 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1595 93),Z3454,Z5492⟩,⟨(R Z519 u43 43),(R (R u107 (R Z2237 u105 105) 107) u108 108),Z3877,Z5845⟩,⟨Z859,(R u116 Z2642 116),Z4668,Z859⟩,⟨(R Z1206 u56 56),(R u121 Z3045 121),(R Z5171 u84 84),(R Z1206 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1653,Z3564,Z5630⟩,⟨Z599,(R u62 Z2351 62),(R Z4159 u84 84),Z6799⟩,⟨(R Z967 u84 84),(R (R Z2766 u118 118) u125 125),(R Z4778 u114 114),(R Z967 u84 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u62 (R u57 Z3125 57) 62),(R Z5235 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R u102 Z1954 102),Z3735,(R Z5685 u100 100)⟩,⟨(R u71 Z736 71),(R u107 Z2444 107),Z4247,Z7301⟩,⟨Z1079,(R u120 Z2859 120),Z4885,Z1079⟩,⟨(R Z1445 u84 84),(R Z3260 u125 125),Z5288,(R Z1445 u84 84)⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z2021 71),Z3805,Z5821⟩,⟨Z801,(R u57 Z2512 57),(R (R Z4492 u100 100) u114 114),(R Z7525 u28 28)⟩,⟨(R u7 Z1137 7),(R u57 Z2941 57),(R (R Z5096 u84 84) u114 114),(R u7 Z1137 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z3351,Z5435,(R u126 (R u93 Z1530 93) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1562,Z3382,(R (R Z5448 u100 100) u114 114)⟩,⟨(R u71 Z369 71),Z2048,Z3859,(R Z5827 u114 114)⟩,⟨(R Z808 u78 78),(R u121 Z2551 121),Z4624,Z7547⟩,⟨(R u71 Z1165 71),(R u121 Z2955 121),(R Z5125 u84 84),(R u71 Z1165 71)⟩⟩,⟨⟨Z141,Z1614,Z3505,Z5501⟩,⟨Z546,Z2260,Z3882,(R Z5856 u114 114)⟩,⟨(R u26 Z882 26),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),Z4695,(R u26 Z882 26)⟩,⟨(R u120 Z1228 120),(R u121 (R u107 Z3056 107) 121),(R Z5185 u84 84),(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z1814 u97 97) u100 100),Z3575,(R Z5639 u114 114)⟩,⟨(R u14 Z654 14),Z2409,(R Z4187 u84 84),Z6920⟩,⟨(R (R Z994 u28 28) u52 52),(R u62 Z2777 62),Z4809,(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1365 u28 28),(R u62 Z3191 62),Z5245,(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z331 71),(R u7 Z1986 7),Z3762,(R (R Z5693 u100 100) u114 114)⟩,⟨(R u71 Z749 71),(R Z2475 u64 64),(R Z4347 u114 114),(R Z7401 u28 28)⟩,⟨Z1095,Z2869,Z4896,Z1095⟩,⟨(R u93 Z1478 93),(R u126 Z3294 126),Z5294,(R u93 Z1478 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1585,Z3425,(R Z5453 u100 100)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u120 (R u102 Z2059 102) 120),Z3864,Z5834⟩,⟨(R u65 Z845 65),(R (R (R Z2584 u34 34) u52 52) u58 58),Z4643,(R u65 Z845 65)⟩,⟨(R u71 Z1172 71),Z3018,(R (R Z5133 u84 84) u100 100),(R u71 Z1172 71)⟩⟩,⟨⟨Z163,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3530,(R Z5591 u100 100)⟩,⟨Z564,Z2319,Z4024,Z5864⟩,⟨(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),Z2741,Z4715,(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u121 (R u107 Z3060 107) 121),(R Z5210 u100 100),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z1836,Z3618,Z5648⟩,⟨(R (R u14 Z676 14) u30 30),(R u107 Z2433 107),(R Z4207 u100 100),Z6947⟩,⟨Z1056,Z2836,Z4836,Z1056⟩,⟨Z1390,Z3211,(R Z5253 u100 100),Z1390⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z2007 71),Z3778,(R Z5698 u100 100)⟩,⟨(R u14 Z770 14),Z2489,Z4439,(R Z7502 u28 28)⟩,⟨(R Z1102 u30 30),(R u120 (R u116 Z2921 116) 120),(R (R Z5061 u84 84) u100 100),(R Z1102 u30 30)⟩,⟨(R u93 Z1487 93),(R u126 (R u120 Z3304 120) 126),(R Z5301 u114 114),(R u93 Z1487 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1591 93),Z3445,Z5486⟩,⟨(R u106 (R u74 Z470 74) 106),(R u120 (R u102 Z2072 102) 120),Z3874,(R Z5841 u114 114)⟩,⟨(R u65 Z853 65),(R Z2635 u52 52),Z4656,(R u65 Z853 65)⟩,⟨Z1182,(R u57 Z3029 57),(R (R Z5166 u84 84) u114 114),Z1182⟩⟩,⟨⟨Z194,Z1640,Z3546,(R Z5597 u100 100)⟩,⟨(R u74 Z573 74),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z4141 u84 84) u100 100),Z6773⟩,⟨Z958,Z2758,(R Z4761 u84 84),Z958⟩,⟨(R u121 Z1277 121),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5218,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z320 71),(R u102 Z1905 102),Z3689,(R (R Z5681 u100 100) u114 114)⟩,⟨(R u7 Z722 7),(R u107 Z2438 107),(R Z4231 u114 114),Z6958⟩,⟨Z1072,(R u120 Z2855 120),Z4881,Z1072⟩,⟨(R (R Z1441 u84 84) u90 90),Z3257,Z5285,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z2016 71),Z3786,(R Z5817 u114 114)⟩,⟨Z777,(R (R Z2506 u108 108) u110 110),Z4463,(R Z7518 u108 108)⟩,⟨(R Z1126 u118 118),(R u57 Z2938 57),(R Z5072 u84 84),(R Z1126 u118 118)⟩,⟨(R (R u93 Z1497 93) u125 125),Z3326,Z5308,(R (R u93 Z1497 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1597,Z3455,(R Z5494 u114 114)⟩,⟨(R u107 Z529 107),(R (R u107 (R Z2238 u105 105) 107) u108 108),Z3878,Z5848⟩,⟨Z864,(R u116 Z2644 116),(R Z4675 u114 114),Z864⟩,⟨(R u120 Z1212 120),(R u121 Z3046 121),(R (R Z5172 u84 84) u114 114),(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1654,Z3566,(R Z5632 u114 114)⟩,⟨(R Z625 u29 29),(R u62 (R u14 Z2358 14) 62),(R Z4163 u84 84),Z6801⟩,⟨(R Z968 u84 84),(R (R Z2767 u118 118) u125 125),Z4782,(R Z968 u84 84)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R u62 (R u57 Z3129 57) 62),Z5239,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R u102 (R u98 Z1957 98) 102),Z3741,(R Z5686 u100 100)⟩,⟨(R u71 Z739 71),(R u107 Z2446 107),Z4248,(R Z7310 u28 28)⟩,⟨Z1082,(R u120 Z2860 120),Z4887,Z1082⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z3261 u125 125),Z5290,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2022 71),Z3806,Z5822⟩,⟨Z802,(R u57 Z2515 57),(R Z4495 u100 100),(R Z7526 u28 28)⟩,⟨(R u7 Z1139 7),(R u57 Z2942 57),(R Z5098 u84 84),(R u7 Z1139 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z3353,(R Z5437 u114 114),(R u126 (R u93 Z1535 93) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1563,Z3384,(R Z5449 u100 100)⟩,⟨(R u71 Z370 71),(R Z2052 u38 38),Z3860,Z5830⟩,⟨(R Z810 u78 78),(R (R Z2556 u97 97) u114 114),(R Z4627 u114 114),(R Z7548 u108 108)⟩,⟨(R u71 Z1167 71),(R u121 Z2957 121),(R (R Z5130 u84 84) u100 100),(R u71 Z1167 71)⟩⟩,⟨⟨Z159,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3509,Z5504⟩,⟨Z551,Z2261,Z3883,(R Z5858 u114 114)⟩,⟨(R u26 Z884 26),Z2722,Z4703,(R u26 Z884 26)⟩,⟨(R Z1229 u84 84),(R u121 Z3057 121),(R Z5188 u84 84),(R Z1229 u84 84)⟩⟩,⟨⟨Z247,Z1823,Z3614,(R Z5641 u114 114)⟩,⟨(R u14 Z667 14),(R u107 Z2428 107),Z4195,(R Z6922 u28 28)⟩,⟨(R (R Z996 u28 28) u52 52),(R u62 Z2781 62),Z4812,(R (R Z996 u28 28) u52 52)⟩,⟨Z1373,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5250 u100 100),Z1373⟩⟩,⟨⟨(R u71 Z332 71),(R u7 Z1987 7),Z3763,(R (R Z5694 u100 100) u114 114)⟩,⟨(R u71 Z751 71),(R Z2477 u64 64),(R Z4348 u114 114),(R Z7448 u28 28)⟩,⟨(R Z1097 u30 30),Z2877,Z4899,(R Z1097 u30 30)⟩,⟨(R u93 Z1479 93),(R u126 (R u120 Z3301 120) 126),Z5296,(R u93 Z1479 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1586,Z3434,Z5481⟩,⟨(R u74 (R u65 Z421 65) 74),(R u120 Z2064 120),Z3866,Z5837⟩,⟨(R u65 Z847 65),(R (R Z2585 u34 34) u58 58),Z4644,(R u65 Z847 65)⟩,⟨(R u71 Z1174 71),(R u57 Z3019 57),(R (R Z5136 u84 84) u100 100),(R u71 Z1174 71)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),Z1633,Z3531,(R (R Z5592 u100 100) u114 114)⟩,⟨(R (R Z569 u10 10) u28 28),Z2320,(R Z4123 u84 84),Z5868⟩,⟨Z917,Z2744,Z4731,Z917⟩,⟨(R u57 (R u26 Z1245 26) 57),Z3071,Z5214,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u7 Z308 7),Z1871,Z3619,Z5649⟩,⟨(R (R u14 (R Z677 u10 10) 14) u30 30),(R u107 Z2434 107),(R Z4208 u100 100),(R Z6949 u28 28)⟩,⟨(R u93 Z1058 93),(R u120 Z2852 120),(R (R Z4843 u100 100) u114 114),(R u93 Z1058 93)⟩,⟨Z1393,(R Z3232 u64 64),(R Z5254 u100 100),Z1393⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2010 71),Z3780,(R Z5703 u100 100)⟩,⟨(R u14 Z771 14),(R (R Z2501 u108 108) u110 110),(R Z4447 u114 114),(R Z7512 u28 28)⟩,⟨Z1105,(R u120 (R u116 Z2923 116) 120),(R Z5065 u84 84),Z1105⟩,⟨(R u93 Z1490 93),(R u126 (R u120 Z3305 120) 126),(R Z5302 u114 114),(R u93 Z1490 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u93 Z1592 93),Z3451,(R Z5488 u114 114)⟩,⟨(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90),(R u120 Z2076 120),Z3875,(R Z5842 u114 114)⟩,⟨(R u65 Z854 65),(R Z2637 u52 52),Z4659,(R u65 Z854 65)⟩,⟨Z1193,(R u57 Z3031 57),(R Z5167 u84 84),Z1193⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1646,Z3550,(R Z5626 u114 114)⟩,⟨(R u74 Z575 74),(R (R Z2345 u110 110) u125 125),(R (R Z4143 u84 84) u100 100),Z6795⟩,⟨Z961,Z2761,Z4776,Z961⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5220,(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1923 u97 97),Z3691,(R Z5682 u100 100)⟩,⟨(R u7 Z725 7),(R u107 Z2439 107),Z4235,Z7182⟩,⟨Z1076,(R u120 Z2856 120),(R Z4883 u114 114),Z1076⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z3258 u125 125),(R Z5286 u114 114),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z2018 71),Z3789,Z5818⟩,⟨Z790,Z2507,Z4467,(R Z7522 u28 28)⟩,⟨(R Z1127 u118 118),(R u57 Z2939 57),(R Z5089 u84 84),(R Z1127 u118 118)⟩,⟨(R (R u93 Z1498 93) u125 125),Z3333,Z5309,(R (R u93 Z1498 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1598,Z3456,(R Z5495 u114 114)⟩,⟨(R u107 Z535 107),(R (R u107 (R Z2239 u105 105) 107) u108 108),Z3879,Z5849⟩,⟨(R u26 Z875 26),(R u116 Z2647 116),(R Z4679 u114 114),(R u26 Z875 26)⟩,⟨(R u120 Z1217 120),(R u121 (R u107 Z3047 107) 121),(R Z5176 u84 84),(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1656,Z3568,Z5634⟩,⟨(R u93 Z641 93),(R u62 (R u14 Z2364 14) 62),(R (R Z4167 u84 84) u114 114),(R Z6802 u108 108)⟩,⟨Z971,(R (R Z2769 u118 118) u125 125),(R Z4801 u100 100),Z971⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R u62 (R u57 Z3130 57) 62),Z5240,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),(R u102 (R u98 Z1963 98) 102),Z3758,(R (R Z5687 u100 100) u114 114)⟩,⟨(R u71 Z740 71),Z2451,Z4251,Z7314⟩,⟨Z1088,Z2862,Z4888,Z1088⟩,⟨(R u93 Z1474 93),(R u126 Z3291 126),Z5291,(R u93 Z1474 93)⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z2023 71),Z3830,(R Z5823 u114 114)⟩,⟨(R Z805 u78 78),(R u57 Z2518 57),(R Z4496 u100 100),(R (R Z7527 u28 28) u108 108)⟩,⟨(R u7 Z1148 7),(R u57 Z2944 57),(R Z5100 u84 84),(R u7 Z1148 7)⟩,⟨(R u126 Z1541 126),Z3372,Z5439,(R u126 Z1541 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13095 ok13095)
