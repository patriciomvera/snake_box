import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s26093 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1035944469373550603) (lf 155655) (lf 155655)) (node (lf 102816082665643) (lf 1053967664244621384) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839151171) (lf 7969849198544423469064) (lf 5839151171) (lf 5839151171)) (lf 3195139)) (node (node (lf 9887652990688889487364) (lf 9150422824656682041388) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 1103472077786349576) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489179290) (lf 8560054943508725055508) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 14563844233) (lf 9150449851752004452406) (lf 14563844233) (lf 14563844233)) (node (lf 12953559227) (lf 1103489673596534846) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798886) (lf 7305703374689027883040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 1581217) (lf 1035930175722487866) (lf 1581217) (lf 1581217)) (node (lf 11953868501719538221060) (lf 7010456377123196321800) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 974947) (lf 7305703380186586021930) (lf 974947) (lf 974947)) (lf 100064618414134))) (node (node (node (lf 1335435) (lf 1053962166686400523) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1026937269984690260) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429731860) (lf 8781623031379431981064) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3195149)) (node (node (lf 1433739) (lf 1053936877918814252) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1103489670241091596) (lf 12282388627) (lf 12282388627)) (node (lf 12986944728738600517664) (lf 8560181044298291658772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506497)) (node (node (lf 14698143899) (lf 1026920777310191670) (lf 14698143899) (lf 14698143899)) (node (lf 106115691405471) (lf 5682227753418909384712) (lf 106115691405471) (lf 106115691405471)) (node (lf 66527500755017) (lf 7969786163542802956324) (lf 66527500755017) (lf 66527500755017)) (lf 3391859)) (node (node (lf 303139) (lf 8043735284817523802176) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 8191075019440519381000) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 7969885249331675054128) (lf 1859795) (lf 1859795)) (lf 102260353220619))) (node (node (node (lf 10000343173) (lf 1053967666190827620) (lf 10000343173) (lf 10000343173)) (node (lf 846773498580123812) (lf 126450683084886) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641372183) (lf 8560036924712169029644) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 14161207443) (lf 8412697176895033917484) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1103472079396962336) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504007363) (lf 7231916392896497319958) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 103364831690900) (lf 9150639002936354357302) (lf 103364831690900) (lf 103364831690900)) (node (lf 175926223028256) (lf 5682263782215928414216) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 7010555472807673069606) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 3691372583) (lf 1035933474257371200) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 7231871349203642138632) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130743) (lf 1071975470918910040) (lf 16712130743) (lf 16712130743)) (lf 1026926274868150283))) (node (node (node (lf 1630343) (lf 7822239236948668891180) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 9150639022727563657306) (lf 11879702699) (lf 11879702699)) (node (lf 12691900403601495457864) (lf 8191327223218675843084) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3457321)) (node (node (lf 10256777044239291965446) (lf 7822257256844736544822) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909034) (lf 134702523793446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108474425541) (lf 828753601236353050) (lf 128108474425541) (lf 128108474425541)) (lf 3342681)) (node (node (lf 12819112095) (lf 8043735281518988918842) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 6272568599774962565128) (lf 5033746499) (lf 5033746499)) (node (lf 61030076833871) (lf 8781505954281794551846) (lf 61030076833871) (lf 61030076833871)) (lf 954857688331354156)) (node (node (lf 7046750217) (lf 119852807929928) (lf 7046750217) (lf 7046750217)) (node (lf 1053962173196812426) (lf 7305703361494888349704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007707) (lf 8560262138778398425162) (lf 1007707) (lf 1007707)) (lf 9328918600)))) (node (node (node (node (lf 548883) (lf 119852807929867) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 1117021358502264904) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 7453367386077380771848) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 1206988890263601156) (lf 8043645201829859950636) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460911) (lf 1103489669972656136) (lf 12953460911) (lf 12953460911)) (node (lf 6510321749) (lf 7453277320681902964756) (lf 6510321749) (lf 6510321749)) (lf 3522871)) (node (node (lf 14564139169) (lf 1026920777310076982) (lf 14564139169) (lf 14564139169)) (node (lf 1581245) (lf 1103492972534120516) (lf 1581245) (lf 1581245)) (node (lf 131407277777095) (lf 8560172043696106668064) (lf 131407277777095) (lf 131407277777095)) (lf 3359079)) (node (node (lf 2886000675) (lf 9150611983537613340730) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 7969687068957837836296) (lf 14295802051) (lf 14295802051)) (node (lf 1007699) (lf 882806693846089776) (lf 1007699) (lf 1007699)) (lf 100064618610742))) (node (node (node (lf 1597603) (lf 125351037239307) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 8486529211176512684116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 6272586616372495335436) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 95668115947654) (lf 954857685445673004) (lf 95668115947654) (lf 95668115947654)) (node (lf 20669939748) (lf 134702523645972) (lf 20669939748) (lf 20669939748)) (node (lf 1859683) (lf 7305604289999667413014) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 120409073868947) (lf 981884780768084022) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 6272523563778688778248) (lf 12953575599) (lf 12953575599)) (node (lf 8121032805) (lf 1044936279626416164) (lf 8121032805) (lf 8121032805)) (lf 3252619)) (node (node (lf 827429) (lf 8634031095177303195712) (lf 827429) (lf 827429)) (node (lf 98531217785703672605851654) (lf 6272631650169745866760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040053) (lf 972881985465417790) (lf 2040053) (lf 2040053)) (lf 102261024309259))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 1117018059967332438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511405016791359471638) (lf 7453250294686092181516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195163)) (node (node (lf 5704425491) (lf 1026915279752134700) (lf 5704425491) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1103473179177041956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8634112179769926238370) (lf 855785094336987158) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260747)) (node (node (lf 1302559) (lf 864793389479493690) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 828743704423596040) (lf 106115557171377) (lf 106115557171377)) (node (lf 109412288176132714901618730) (lf 8560081975002093977638) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539325)) (node (node (lf 88859811120685952352403462) (lf 8634103152771341254720) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 8191102041038283653128) (lf 57729259970569) (lf 57729259970569)) (node (lf 2039929) (lf 8560172060188781084734) (lf 2039929) (lf 2039929)) (lf 1053947873035026443))) (node (node (node (lf 9740205138888510980100) (lf 8412535047308448284716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 1053968763756265568) (lf 11745452199) (lf 11745452199)) (node (lf 51133398212635) (lf 7305604288900155785236) (lf 51133398212635) (lf 51133398212635)) (lf 3260715)) (node (node (lf 819742003734659206) (lf 8412553067204515938358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559987) (lf 1103500667102363686) (lf 105016045559987) (lf 105016045559987)) (node (lf 1099005867797004452) (lf 8560262112390119358490) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490139)) (node (node (lf 14966579355) (lf 8634031091878768312378) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 7231799291609604079624) (lf 13624713411) (lf 13624713411)) (node (lf 1958123) (lf 8560172046994641551398) (lf 1958123) (lf 1958123)) (lf 94567328907308)) (node (node (lf 7046832137) (lf 128649974693960) (lf 7046832137) (lf 7046832137)) (node (lf 1613965) (lf 8781442887394336833544) (lf 1613965) (lf 1613965)) (lf 893021) (lf 126453166161992)))) (node (node (node (node (lf 1204357) (lf 126452897726550) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1035944469373567060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 7969885227341442498568) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 1417357) (lf 8633941012189639344172) (lf 1417357) (lf 1417357)) (node (lf 450611) (lf 972852294557827080) (lf 450611) (lf 450611)) (node (lf 53332690001999) (lf 891813891221798932) (lf 53332690001999) (lf 53332690001999)) (lf 3473723)) (node (node (lf 972878685320429716) (lf 8043735279319965663286) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356244527) (lf 1103500669249847366) (lf 35738356244527) (lf 35738356244527)) (node (lf 8781695141208057757862) (lf 828753601907441700) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851)) (node (node (lf 15235063971) (lf 954868679756546112) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 6272613635771236352008) (lf 14295801989) (lf 14295801989)) (node (lf 13651140118577370775602) (lf 1044936280431722544) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1116992772206690358))) (node (node (node (lf 1409359877) (lf 128651921014880) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 9150621005030519259220) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 828752500785184780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 2214731785) (lf 9150539918246993887276) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 134702523662358) (lf 1499191) (lf 1499191)) (node (lf 6913024035) (lf 6494001593950499291158) (lf 6913024035) (lf 6913024035)) (lf 3211591)) (node (node (lf 12684894363) (lf 1026920777310273590) (lf 12684894363) (lf 12684894363)) (node (lf 12819325103) (lf 7231754255613330292744) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 8560181053094384680996) (lf 136904835916005) (lf 136904835916005)) (lf 3449251)) (node (node (lf 125905692565637) (lf 1026926274868330560) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356253318) (lf 7305649318299359805448) (lf 13356253318) (lf 13356253318)) (node (lf 8121147495) (lf 1044942878038360132) (lf 8121147495) (lf 8121147495)) (lf 1035930175722176523))) (node (node (node (lf 1105927) (lf 1117019160485757030) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 1035947767908532314) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 7305703363693911605260) (lf 66526426882133) (lf 66526426882133)) (lf 3490079)) (node (node (lf 14295408787) (lf 8486529189186280128556) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1103486373316771876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930430971973) (lf 1044936278686892054) (lf 59930430971973) (lf 59930430971973)) (lf 3391829)) (node (node (lf 6375612447) (lf 102260353335354) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118368) (lf 7969660047360073564168) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130857656139946) (lf 909828290939273254) (lf 130857656139946) (lf 130857656139946)) (lf 9060483083)) (node (node (lf 1035927981061849222) (lf 9150639008433912496192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 828755799051681800) (lf 1663051) (lf 1663051)) (node (lf 206716307046488) (lf 8560199085085080240196) (lf 206716307046488) (lf 206716307046488)) (lf 116557292929096))) (node (node (node (lf 221195) (lf 837764093523214380) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 9150639028225121796196) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 7010510426915794632724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457325)) (node (node (lf 14563942551) (lf 864791188845625398) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276715) (lf 1103489672254357546) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616135) (lf 6494001599448057430048) (lf 61029942616135) (lf 61029942616135)) (lf 3342687)) (node (node (lf 1318945) (lf 1035930175722405946) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 8191029983444245594120) (lf 14161600707) (lf 14161600707)) (node (lf 16040943847) (lf 7969903258232626429990) (lf 16040943847) (lf 16040943847)) (lf 1035922481624170540)) (node (node (lf 1400875) (lf 1035947767908483144) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 909828288926007304) (lf 7449731147) (lf 7449731147)) (lf 16577847519) (lf 116557292945492)))) (node (node (node (node (lf 1204359) (lf 1026940570868416602) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8412697198885266473044) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 8560199052099731406856) (lf 51133264076821) (lf 51133264076821)) (lf 3227913)) (node (node (lf 647199) (lf 981879282807144492) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1103466580496564236) (lf 3959873587) (lf 3959873587)) (node (lf 14967070879) (lf 7305793440084505690132) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 10404224882845061103626) (lf 8634031089679745056822) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 1103509466550960216) (lf 34638576148511) (lf 34638576148511)) (node (lf 1908841) (lf 828755800930730020) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 12013887651) (lf 1026926274868215872) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 7453367408067613327408) (lf 2007219) (lf 2007219)) (lf 102263641669690))) (node (node (node (lf 2483200005) (lf 1035953267681312868) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 1035947767908483158) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775721031) (lf 7010510422517748121612) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 1812111379) (lf 1035922479141011500) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 1103509462121775126) (lf 65424633159703) (lf 65424633159703)) (node (lf 15772459235) (lf 7305658333195195957270) (lf 15772459235) (lf 15772459235)) (lf 3342663)) (node (node (lf 12684894357) (lf 8634103147273783115830) (lf 12684894357) (lf 12684894357)) (node (lf 7084410014100092207262) (lf 8190984947447971807240) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1925227) (lf 7010528451209908797478) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 125355399856260) (lf 8412697187890150195264) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 6272640657369000624136) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798647) (lf 1044943977549987910) (lf 7986798647) (lf 7986798647)) (lf 1116994971498381370))) (node (node (node (lf 581639) (lf 1117021359777448042) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 8634103167064992415834) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 8560145011103226118156) (lf 53332287332425) (lf 53332287332425)) (lf 3277089)) (node (node (lf 14295408773) (lf 9150620983040286703660) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1103500666968145956) (lf 16711688377) (lf 16711688377)) (node (lf 13134568226422340206628) (lf 8191246163922941165590) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3539285)) (node (node (lf 6375596055) (lf 1035930175722291258) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 5682272789415183171592) (lf 1597507) (lf 1597507)) (node (lf 7315742821) (lf 1071957877524906022) (lf 7315742821) (lf 7315742821)) (lf 864785690750451723)) (node (node (lf 2617548809) (lf 1026937269984591944) (lf 2617548809) (lf 2617548809)) (node (lf 14698504387) (lf 7969759126551875895304) (lf 14698504387) (lf 14698504387)) (node (lf 1121531563521933496) (lf 8781695121958818873412) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 119855827861576))) (node (node (node (lf 1269899) (lf 837764095133827116) (lf 1269899) (lf 1269899)) (node (lf 35737416622125) (lf 1103463281693196296) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066907) (lf 8560036929110215540756) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 10805747849) (lf 864791190456238134) (lf 10805747849) (lf 10805747849)) (node (lf 855787295844221082) (lf 134703329247300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 56631493189671) (lf 7305658338692754096160) (lf 56631493189671) (lf 56631493189671)) (lf 3490145)) (node (node (lf 1297089471455674384) (lf 8412697184591615311930) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1613893) (lf 6051225685288554807304) (lf 1613893) (lf 1613893)) (node (lf 1958065) (lf 8560262118987189125158) (lf 1958065) (lf 1958065)) (lf 1116987274648551468)) (node (node (lf 58827831861283) (lf 126450683084872) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (lf 16510730430) (lf 116557561462868))))) (node (node (node (node (node (lf 548871) (lf 1053958868151468043) (lf 548871) (lf 548871)) (node (lf 129204361732267) (lf 1117018059967332424) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151123) (lf 8560145008904202862600) (lf 5839151123) (lf 5839151123)) (lf 3219847)) (node (node (lf 1206973497100812292) (lf 864785691287486508) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4362477585) (lf 1103473177297993736) (lf 4362477585) (lf 4362477585)) (node (lf 120410617757850) (lf 828759098391920660) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 14564139157) (lf 100061330079798) (lf 14564139157) (lf 14564139157)) (node (lf 12685107373) (lf 972881981371777086) (lf 12685107373) (lf 12685107373)) (node (lf 108203214755541699262988326) (lf 8560081971703559094304) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424613)) (node (node (lf 2617548835) (lf 1053944574500405306) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 7231817306008113594376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 974931) (lf 7453277332776530870314) (lf 974931) (lf 974931)) (lf 954863185621057590))) (node (node (node (lf 1597579) (lf 1117012563415990362) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 1035944469373648980) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544182333624451366932) (lf 8560289124092278980616) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244301)) (node (node (lf 1302663) (lf 1116987273641525292) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 1103492968776024076) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401457348640) (lf 8560199058696801173524) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522881)) (node (node (lf 14698111123) (lf 1035927976699150390) (lf 14698111123) (lf 14698111123)) (node (lf 12953575611) (lf 5903588682303826657288) (lf 12953575611) (lf 12953575611)) (node (lf 8121032807) (lf 8560081973902582349860) (lf 8121032807) (lf 8121032807)) (lf 3424627)) (node (node (lf 3020202019) (lf 954868680561950784) (lf 3020202019) (lf 3020202019)) (node (lf 56630687883331) (lf 8560009900915381501960) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859763) (lf 8560181059691454447664) (lf 1859763) (lf 1859763)) (lf 981886979388424203))) (node (node (node (lf 11074084997) (lf 1053967664244621323) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 128649974775894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65426780905495) (lf 8781397853597086302220) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 14161240211) (lf 8486484153190006341676) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 134702523744288) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 7305703369191469744150) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 103364831690892) (lf 864793387868880954) (lf 103364831690892) (lf 103364831690892)) (node (lf 175926222913568) (lf 5903624711100845686792) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609034) (lf 7231916401692590342182) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441021)) (node (node (lf 6912598055) (lf 1053947873035288640) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 7305658325498614562824) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023655) (lf 1044957171689521246) (lf 2023655) (lf 2023655)) (lf 1035933476472012864))) (node (node (node (lf 1122313) (lf 819749695953223724) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1035953265466703968) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 8560262104693537964044) (lf 16711885013) (lf 16711885013)) (lf 3522857)) (node (node (lf 84023517546408279781031942) (lf 837769592020877366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 101166210834470) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 125909316706469) (lf 7010510430214329516058) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 14966595743) (lf 954865382027067450) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 6493929528659879837704) (lf 5570617411) (lf 5570617411)) (node (lf 13503516619794991923246) (lf 7305793449980110340134) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94563771711499)) (node (node (lf 3288637449) (lf 6443155528) (lf 3288637449) (lf 3288637449)) (node (lf 1663173) (lf 7453277314084833198088) (lf 1663173) (lf 1663173)) (node (lf 1007675) (lf 8560289168072744091736) (lf 1007675) (lf 1007675)) (lf 125353386082376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060483158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 981901273039814740) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 7969876220142187741192) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 11610988677) (lf 864785692898099244) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 1103490769484300296) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 8560081965106489327636) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 14564139145) (lf 1035927976699035702) (lf 14564139145) (lf 14564139145)) (node (lf 1548461) (lf 1103500669115629636) (lf 1548461) (lf 1548461)) (node (lf 131407277777063) (lf 8560181050895361425440) (lf 131407277777063) (lf 131407277777063)) (lf 3408231)) (node (node (lf 11208532131) (lf 8634112156672061128762) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8559982879317617229832) (lf 15369543875) (lf 15369543875)) (node (lf 1007667) (lf 891813893100847152) (lf 1007667) (lf 1007667)) (lf 1026920777309929483))) (node (node (node (lf 7158066364012550996100) (lf 125353654517856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 8634103163766457532500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 3211535)) (node (node (lf 1140957193) (lf 8412670155297269645356) (lf 1140957193) (lf 1140957193)) (node (lf 20669939732) (lf 1103489670777962516) (lf 20669939732) (lf 20669939732)) (node (lf 6913040483) (lf 6125057705276382412822) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 8043618172539877081226) (lf 8412697182392592056374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 6493884492663606050824) (lf 12953575583) (lf 12953575583)) (node (lf 7047258185) (lf 8560145024297365651492) (lf 7047258185) (lf 7047258185)) (lf 3375481)) (node (node (lf 3020201989) (lf 9150539929242110165056) (lf 3020201989) (lf 3020201989)) (node (lf 98531217821732469624815622) (lf 6493992579054663139336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 1044939579503476798) (lf 2007269) (lf 2007269)) (lf 102263910301754))) (node (node (node (lf 11074183301) (lf 1053968765702455398) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1053968763756265558) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 828759097855049740) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 5704425477) (lf 1035922479141093420) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 1103475378200330276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 882806692101259286) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 2214846491) (lf 8486367067296275890234) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171361) (lf 7231790284410349322248) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411962027) (lf 855785095410728998) (lf 131407411962027) (lf 131407411962027)) (lf 3383707)) (node (node (lf 127005875298467) (lf 9150611986836148224064) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 8560036922513145774088) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988264484952) (lf 8560181067388035842110) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1116998269764829248))) (node (node (node (lf 9195012228) (lf 8486322023603420708908) (lf 9195012228) (lf 9195012228)) (node (lf 12819226795) (lf 1117019159478976608) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 6272640663966070390804) (lf 52232909840411) (lf 52232909840411)) (lf 3326251)) (node (node (lf 10805764245) (lf 8486340043499488362550) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559979) (lf 972868787232243750) (lf 105016045559979) (lf 105016045559979)) (node (lf 1099004218327990436) (lf 6125057710773940551712) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539291)) (node (node (lf 12819095703) (lf 9150539925943575281722) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 7305586267904576503816) (lf 14161584323) (lf 14161584323)) (node (lf 16040943791) (lf 8781532975879558823974) (lf 16040943791) (lf 16040943791)) (lf 1026915282369413164)) (node (node (lf 1333122667527847972) (lf 136347495612488) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13557596300) (lf 855785093397463048) (lf 13557596300) (lf 13557596300)) (lf 208915397443676) (lf 128651921014856)))) (node (node (node (node (lf 1335429) (lf 126450683002891) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 1053958868151484500) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51132995624981) (lf 8191246156226359771144) (lf 51132995624981) (lf 51132995624981)) (lf 3383707)) (node (node (lf 253969) (lf 9150449846254446313516) (lf 253969) (lf 253969)) (node (lf 483379) (lf 1103503963624030216) (lf 483379) (lf 483379)) (node (lf 52232909938767) (lf 909828289731313684) (lf 52232909938767) (lf 52232909938767)) (lf 3506491)) (node (node (lf 972878684649324680) (lf 954863183003811894) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356244511) (lf 1103509465343000646) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076843046387410583718) (lf 7305658340891777351716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003)) (node (node (lf 11476983971) (lf 105558888218688) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 6493974564656153624584) (lf 15369543813) (lf 15369543813)) (node (lf 2023669) (lf 1071957878195994672) (lf 2023669) (lf 2023669)) (lf 1116992771199516683))) (node (node (node (lf 4630585349) (lf 136348502524000) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 9150639019429028773972) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098995421161226388) (lf 8560027917512914272268) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 3288473609) (lf 981879282807259180) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 1103489670912180246) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181459523) (lf 828753600967917590) (lf 7181459523) (lf 7181459523)) (lf 3227975)) (node (node (lf 10403094669) (lf 1053942375477149750) (lf 10403094669) (lf 10403094669)) (node (lf 12819325087) (lf 7305541231908302716936) (lf 12819325087) (lf 12819325087)) (node (lf 16712016103) (lf 8781695104366632828964) (lf 16712016103) (lf 16712016103)) (lf 3473785)) (node (node (lf 94569074278532) (lf 1035933474257289280) (lf 94569074278532) (lf 94569074278532)) (node (lf 126457193447558) (lf 7453223270889304653832) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147479) (lf 1071964475802632260) (lf 8121147479) (lf 8121147479)) (lf 1035930178205564986))) (node (node (node (lf 73735) (lf 1117019159478976523) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1053962166686449754) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 8191147079233580695564) (lf 53332287348809) (lf 53332287348809)) (lf 3178785)) (node (node (lf 1220741) (lf 8634103141776224976940) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 1103489671851704356) (lf 12953526455) (lf 12953526455)) (node (lf 57731139018789) (lf 7305766419586253045782) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 2080595991) (lf 981886979388538938) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 8191020976244990836744) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130857655943338) (lf 972878685722574886) (lf 130857655943338) (lf 130857655943338)) (lf 126452897726475)) (node (node (lf 1035927981531652230) (lf 116554004594760) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500754599946) (lf 7010528434717234380808) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775325369) (lf 8560262135479863541828) (lf 136905775325369) (lf 136905775325369)) (lf 116557561364552))) (node (node (node (lf 352267) (lf 7822257251347178405932) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 9150639029324633423974) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357895706) (lf 7231871355800711905300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522861)) (node (node (lf 12416376969) (lf 7822284278442500816950) (lf 12416376969) (lf 12416376969)) (node (lf 105015911276699) (lf 1103490771766001706) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103)) (lf 3375457)) (node (node (lf 53330676293663) (lf 1053944574500323386) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 8559964864919107715080) (lf 15235342531) (lf 15235342531)) (node (lf 16040943791) (lf 8560199068592405823526) (lf 16040943791) (lf 16040943791)) (lf 1053936879865249836)) (node (node (lf 58827831877675) (lf 1053962166686400584) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 972878683709308936) (lf 6375989319) (lf 6375989319)) (lf 16577716415) (lf 116554004594699)))) (node (node (node (node (lf 1335431) (lf 1026940568519524363) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 8486484175180238897236) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 8781559980984648679432) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 647215) (lf 94564443029548) (lf 647215) (lf 647215)) (node (lf 3691405347) (lf 1103469879031496716) (lf 3691405347) (lf 3691405347)) (node (lf 14967062686) (lf 8560172037099036901396) (lf 14967062686) (lf 14967062686)) (lf 3375425)) (node (node (lf 10404368998033136959498) (lf 9150539923744552026166) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732412989545260630046) (lf 1103512766159634536) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500755045) (lf 828759099465662500) (lf 66527500755045) (lf 66527500755045)) (lf 3309935)) (node (node (lf 15235113123) (lf 1035933474257174592) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 7305631303900850290696) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 7969876242132420296752) (lf 2023651) (lf 2023651)) (lf 102259413696523))) (node (node (node (lf 4630683653) (lf 1035953265466703883) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1053962166686400598) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 7231871351402665394188) (lf 52232775720983) (lf 52232775720983)) (lf 3277077)) (node (node (lf 1812127763) (lf 1053936877918928940) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1103472078994309146) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789635) (lf 7969741119849947774998) (lf 15369789635) (lf 15369789635)) (lf 3375433)) (node (node (lf 12684894349) (lf 9150611981338590085174) (lf 12684894349) (lf 12684894349)) (node (lf 1581121) (lf 8559919828922833928200) (lf 1581121) (lf 1581121)) (node (lf 61030211084363) (lf 8560054953404329705510) (lf 61030211084363) (lf 61030211084363)) (lf 3219847)) (node (node (lf 125355869642884) (lf 8486484164185122619456) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 6494001586253917896712) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986667575) (lf 1071965575314260038) (lf 7986667575) (lf 7986667575)) (lf 105562176553024))) (node (node (node (lf 1122439) (lf 6863008545114027376684) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 9150612001129799385178) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 8560172032700990390284) (lf 66526963769429) (lf 66526963769429)) (lf 3211559)) (node (node (lf 47832447049751) (lf 9150638997438796218412) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261814) (lf 1103503965503078436) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134550210374361710628) (lf 8560181045397803286550) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359063)) (node (node (lf 86441664369572614550798358) (lf 1053944574500208698) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4765294659) (lf 5903633718300100444168) (lf 4765294659) (lf 4765294659)) (node (lf 7315742765) (lf 7305766428382346068006) (lf 7315742765) (lf 7315742765)) (lf 94567060275244)) (node (node (lf 7046750245) (lf 1035944469373550664) (lf 7046750245) (lf 7046750245)) (node (lf 15772246211) (lf 828759097586614280) (lf 15772246211) (lf 15772246211)) (node (lf 1121531563521802424) (lf 8191327255104513048646) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 119852807815179))) (node (node (node (lf 1400971) (lf 8412553061706957799468) (lf 1400971) (lf 1400971)) (node (lf 4362477615) (lf 1103464381204840456) (lf 4362477615) (lf 4362477615)) (node (lf 122610245001371) (lf 8781397857995132813332) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 12416458901) (lf 8412580088802280210486) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844155546) (lf 134703463465030) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 65428391780423) (lf 7969741125347505913888) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)) (node (node (lf 1319071) (lf 8634058113476532584506) (lf 1319071) (lf 1319071)) (node (lf 46734143692867) (lf 6125012661583527231496) (lf 46734143692867) (lf 46734143692867)) (node (lf 1908913) (lf 8781623047872106397734) (lf 1908913) (lf 1908913)) (lf 1116987273641295883)) (node (node (lf 90067113590792198824411146) (lf 128649974775880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 7231979435594699227144) (lf 5839167571) (lf 5839167571)) (lf 16510599358) (lf 1026937269984591883))))) (node (node (node (node (node (lf 155659) (lf 1117009264881107028) (lf 155659) (lf 155659)) (node (lf 102815948431523) (lf 1053968763756265544) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 8781505937789120135176) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 9887652990688889487364) (lf 7822284272944942678060) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215908654132681342992) (lf 1103475376321282056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321755) (lf 7231916391796985692180) (lf 6510321755) (lf 6510321755)) (lf 3408183)) (node (node (lf 12416458889) (lf 981884780365283382) (lf 12416458889) (lf 12416458889)) (node (lf 1548475) (lf 1103509464806129726) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118569510) (lf 1044936279357980704) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457381)) (node (node (lf 2885984291) (lf 1116994970223116346) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 7305604282303086018568) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974899) (lf 1044936280029069354) (lf 974899) (lf 974899)) (lf 100064618528822))) (node (node (node (lf 1335443) (lf 1117012562409111563) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 1053958868151566420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544200349672429617172) (lf 6124985642184786214924) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3260685)) (node (node (lf 1433735) (lf 954857684774584364) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1103500665357533196) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457315872) (lf 8560262109091584475156) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567)) (node (node (lf 14698373275) (lf 1053942375477067830) (lf 14698373275) (lf 14698373275)) (node (lf 106115691372703) (lf 6051162634893771505672) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274569) (lf 882806693040783396) (lf 7047274569) (lf 7047274569)) (lf 3506547)) (node (node (lf 368677) (lf 8412670166292385923136) (lf 368677) (lf 368677)) (node (lf 56630687948871) (lf 8781370829800298774536) (lf 56630687948871) (lf 56630687948871)) (node (lf 1728691) (lf 8560262124484747264048) (lf 1728691) (lf 1728691)) (lf 102261024309255))) (node (node (node (lf 13221568645) (lf 1117018059967332359) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 136347495694422) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038939215151174) (lf 6494019602851450667020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 8634058105779951190060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1103500666699710496) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 7969786155846221561878) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 103364428988556) (lf 7822284280641524072506) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691421881) (lf 6124985639985762959368) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288176133265261609002) (lf 7305703377987562766374) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473789)) (node (node (lf 6912663591) (lf 1116998268757999680) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745221) (lf 7453232278088559411208) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023607) (lf 1071984267011932264) (lf 2023607) (lf 2023607)) (lf 1035933474257109003))) (node (node (node (lf 4899020805) (lf 8043600165833586163756) (lf 4899020805) (lf 4899020805)) (node (lf 12819243183) (lf 1053967664244621408) (lf 12819243183) (lf 12819243183)) (node (lf 16644776148) (lf 8560289126291302236172) (lf 16644776148) (lf 16644776148)) (lf 3195179)) (node (node (lf 12282159251) (lf 8043618185729653817398) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 1103489671985922086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108474179749) (lf 7453250302382673575962) (lf 128108474179749) (lf 128108474179749)) (lf 3391835)) (node (node (lf 10671579287) (lf 8412670162993851039802) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 828744803935240200) (lf 6644359235) (lf 6644359235)) (node (lf 1648378493358686254) (lf 7453367402570055188518) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 981879282806915083)) (node (node (lf 7046832165) (lf 125351037157448) (lf 7046832165) (lf 7046832165)) (node (lf 1663117) (lf 7969786148149640167432) (lf 1663117) (lf 1663117)) (node (lf 1007725) (lf 8781695132953935151192) (lf 1007725) (lf 1007725)) (lf 125353654517832)))) (node (node (node (node (lf 1106053) (lf 125353386082390) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 116554675699796) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 8191237149027105013768) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 1155205) (lf 8412580083304722071596) (lf 1155205) (lf 1155205)) (node (lf 105564995961004) (lf 1103492968507588616) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690034775) (lf 8781442893991406600212) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 828750302433935496) (lf 1053942375476953142) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1564735) (lf 1103509465208782916) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 8560262115688654241824) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383)) (node (node (lf 11476967587) (lf 9150620990736868098106) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 6051252706886319079432) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 909828291610361904) (lf 811059) (lf 811059)) (lf 1035927978913873974))) (node (node (node (lf 1089541) (lf 126452897726560) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 9150611997831264501844) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109380) (lf 6125057699778824273932) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244303)) (node (node (lf 2214731789) (lf 8486457131592242069548) (lf 2214731789) (lf 2214731789)) (node (lf 169328146415636) (lf 1103500665894404116) (lf 169328146415636) (lf 169328146415636)) (node (lf 7181475939) (lf 6493992586751244533782) (lf 7181475939) (lf 7181475939)) (lf 3260741)) (node (node (lf 10805797013) (lf 8634058111277509328950) (lf 10805797013) (lf 10805797013)) (node (lf 105015911309471) (lf 828739306377019400) (lf 105015911309471) (lf 105015911309471)) (node (lf 8121032777) (lf 7305793448880598712356) (lf 8121032777) (lf 8121032777)) (lf 3408249)) (node (node (lf 6778363941) (lf 981890277923536960) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768226848774) (lf 828752500516749320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007253) (lf 891820490707484740) (lf 2007253) (lf 2007253)) (lf 1026922976333217803))) (node (node (node (lf 13221666949) (lf 1053968763756265483) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1117021358502264918) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 7010555458514021908492) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 1243039678052057092) (lf 1053936877919010860) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 1103478676735262756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930162520101) (lf 891813891356016662) (lf 59930162520101) (lf 59930162520101)) (lf 3342667)) (node (node (lf 2214846487) (lf 8633941019886220738618) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 7305577260705321746440) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411765419) (lf 882806693175001126) (lf 131407411765419) (lf 131407411765419)) (lf 9060286475)) (node (node (lf 819750800901554310) (lf 8634112159970596012096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098123534404) (lf 8781397851398063046664) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 206716307161192) (lf 8560262132181328658494) (lf 206716307161192) (lf 206716307161192)) (lf 1116998268757737483))) (node (node (node (lf 1138699) (lf 8633895976193365557292) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1117021358502264928) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 6494001592850987663380) (lf 50033349713947) (lf 50033349713947)) (lf 3391789)) (node (node (lf 10134659209) (lf 8633913996089433210934) (lf 10134659209) (lf 10134659209)) (node (lf 105016045559963) (lf 1103509463195516966) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099005867796758692) (lf 6493992592248802672672) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3211615)) (node (node (lf 14966579351) (lf 102261024538682) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 7453160220494521352200) (lf 15235326147) (lf 15235326147)) (node (lf 1958119) (lf 7969885243834116915238) (lf 1958119) (lf 1958119)) (lf 1035922481355735084)) (node (node (lf 1333122666856742920) (lf 119853210615880) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 2007229) (lf 136348502523976)))) (node (node (node (node (lf 1597573) (lf 136348502523990) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 1117009263874195540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734814781461) (lf 8560181037701221892104) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 385041) (lf 954857684640268332) (lf 385041) (lf 385041)) (node (lf 417827) (lf 1103509461182251016) (lf 417827) (lf 417827)) (node (lf 105784551419033653416149022) (lf 1044936278552674324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875)) (node (node (lf 972878685320429704) (lf 8412670160794827784246) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356211759) (lf 1103512763877933126) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266164902) (lf 7969741127546529169444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387)) (node (node (lf 12013854883) (lf 981890277923422272) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 828750301493461000) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 8560145030894435418160) (lf 2007267) (lf 2007267)) (lf 1116992772475125814))) (node (node (node (lf 1409392645) (lf 136347495694347) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 119853210615894) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070629994644) (lf 6494001588452941152268) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178773)) (node (node (lf 3288604689) (lf 94564443144236) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1103490770423824406) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181459491) (lf 7010510428015306260502) (lf 7181459491) (lf 7181459491)) (lf 3260743)) (node (node (lf 12684845205) (lf 1116992771199860790) (lf 12684845205) (lf 12684845205)) (node (lf 12819292335) (lf 7453115184498247565320) (lf 12819292335) (lf 12819292335)) (node (lf 16712016101) (lf 6494019617145101828134) (lf 16712016101) (lf 16712016101)) (lf 3506553)) (node (node (lf 125355869642914) (lf 1053947873035206720) (lf 125355869642914) (lf 125355869642914)) (node (lf 15436669062) (lf 7969732104954111623176) (lf 15436669062) (lf 15436669062)) (node (lf 8121147447) (lf 972886383511928902) (lf 8121147447) (lf 8121147447)) (lf 1053944574500093963))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1117012562409160794) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 8560081960708442816524) (lf 66526963769431) (lf 66526963769431)) (lf 3211553)) (node (node (lf 1745045) (lf 9150611975841031946284) (lf 1745045) (lf 1745045)) (node (lf 136902151184567) (lf 1103490771363348516) (lf 136902151184567) (lf 136902151184567)) (node (lf 59930162274341) (lf 8560172038198548529174) (lf 59930162274341) (lf 59930162274341)) (lf 3473749)) (node (node (lf 4228112411) (lf 102261024423994) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 8559955857719852957704) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129207784521898) (lf 999900283486847014) (lf 129207784521898) (lf 129207784521898)) (lf 136348502523915)) (node (node (lf 8486322024707295297670) (lf 981901273039798344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 7305676339897124077576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835801273) (lf 8781623064364780814404) (lf 136904835801273) (lf 136904835801273)) (lf 9060401224))) (node (node (node (lf 614411) (lf 837764094462738476) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 134704670924888) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 7305658332095684329492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309873)) (node (node (lf 14563860617) (lf 864791189785149494) (lf 14563860617) (lf 14563860617)) (node (lf 105015911211163) (lf 1103509463463952426) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 7010510433512864399392) (lf 57731273252903) (lf 57731273252903)) (lf 3408225)) (node (node (lf 53330676293649) (lf 1116994970223034426) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 8781325793804024987656) (lf 14161633475) (lf 14161633475)) (node (lf 1958121) (lf 8781559997477323096102) (lf 1958121) (lf 1958121)) (lf 1053936877918584843)) (node (node (lf 58827026554915) (lf 1117012562409111624) (lf 58827026554915) (lf 58827026554915)) (node (lf 7449731143) (lf 999900281473581064) (lf 7449731143) (lf 7449731143)) (lf 16040845503) (lf 981901273039798283)))) (node (node (node (node (lf 1597575) (lf 1026940571136852058) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8634058127770183745620) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 8191327221019652587528) (lf 51132995510293) (lf 51132995510293)) (lf 3326217)) (node (node (lf 81605370723245044590002182) (lf 1026915279751938092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 1103472078054785036) (lf 12550856883) (lf 12550856883)) (node (lf 53332690018337) (lf 7453376399873705295892) (lf 53332690018337) (lf 53332690018337)) (lf 3408193)) (node (node (lf 85232590957989897410068490) (lf 981884780365398070) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405495) (lf 5460866824533992112136) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273498697) (lf 7231916400593078714404) (lf 57731273498697) (lf 57731273498697)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 1053947873035092032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 7453205256490795139080) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 8560172052492199690288) (lf 2023635) (lf 2023635)) (lf 102263910105146))) (node (node (node (lf 4630814725) (lf 1035953267949748324) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 1117012562409111638) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 7305658327697637818380) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 5570224147) (lf 1116987273641639980) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 1103475377529241626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789603) (lf 8560036930209727168534) (lf 15369789603) (lf 15369789603)) (lf 3408201)) (node (node (lf 12684796045) (lf 8634112154473037873206) (lf 12684796045) (lf 12684796045)) (node (lf 35738356162593) (lf 8781280757807751200776) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930565173323) (lf 8781415882289246978086) (lf 59930565173323) (lf 59930565173323)) (lf 3375485)) (node (node (lf 3154436131) (lf 9150566950839874437184) (lf 3154436131) (lf 3154436131)) (node (lf 40136939708425) (lf 828753600028393480) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040055) (lf 1044946176573243466) (lf 2040055) (lf 2040055)) (lf 954868683447631936))) (node (node (node (lf 1237127) (lf 7084369473998944649260) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 8634112174264247173210) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 8560181039900245147660) (lf 66526426865737) (lf 66526426865737)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 7084387493895012302902) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 1103509463061299236) (lf 1531963) (lf 1531963)) (node (lf 13134568224772871192612) (lf 8781541974282720559126) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424599)) (node (node (lf 10805829787) (lf 1116994970222919738) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 6051207670890045292552) (lf 5033730115) (lf 5033730115)) (node (lf 7315693613) (lf 7453340380972290916390) (lf 7315693613) (lf 7315693613)) (lf 94567328710700)) (node (node (lf 3288653833) (lf 1053958868151468104) (lf 3288653833) (lf 3288653833)) (node (lf 15772377291) (lf 7010555456314998652936) (lf 15772377291) (lf 15772377291)) (node (lf 9187586568371679461560) (lf 8560262136579375169606) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 119856096297032))) (node (node (node (lf 1663115) (lf 8486340038001930223660) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 1103469878763061256) (lf 4362477613) (lf 4362477613)) (node (lf 122060489244874) (lf 6494019607249497178132) (lf 122060489244874) (lf 122060489244874)) (lf 3473717)) (node (node (lf 14563942549) (lf 8486367065097252634678) (lf 14563942549) (lf 14563942549)) (node (lf 846779546229620890) (lf 134704671424600) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029808136231) (lf 8560036935707285307424) (lf 61029808136231) (lf 61029808136231)) (lf 3539297)) (node (node (lf 12953329823) (lf 9150566947541339553850) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 6493947543058389352456) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973810352) (lf 828759099868315690) (lf 15973810352) (lf 15973810352)) (lf 1116987274916986924)) (node (node (lf 90068884478223274941366282) (lf 136347495694408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 7305766411889671651336) (lf 6107603027) (lf 6107603027)) (lf 15973728446) (lf 1026937272601968724))))) (node (node (node (node (node (lf 548875) (lf 1117009263874179083) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 1117019159478976584) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 7305793433487435923464) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 1206988890464952330) (lf 864785692227010604) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879702701) (lf 134702523547656) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 7305703368091958116372) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 14563942537) (lf 100062001168438) (lf 14563942537) (lf 14563942537)) (node (lf 12953559213) (lf 1103490773510832196) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563297027211302) (lf 7305793446681575456800) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539301)) (node (node (lf 3422855203) (lf 8634103149472806371386) (lf 3422855203) (lf 3422855203)) (node (lf 11953940565910645915652) (lf 7453178234893030866952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007715) (lf 8560172049193664806954) (lf 1007715) (lf 1007715)) (lf 981884783385329718))) (node (node (node (lf 1597587) (lf 125353386082400) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 1117009263874277460) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307530437) (lf 8559955859918876213260) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 1433759) (lf 8043735273822407524396) (lf 1433759) (lf 1433759)) (node (lf 837769598262853778) (lf 1103509461450686476) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1585320401323098144) (lf 8781695095570539806740) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178821)) (node (node (lf 120409073901723) (lf 1116992771199778870) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575607) (lf 6124949611188743929864) (lf 12953575607) (lf 12953575607)) (node (lf 66527500738633) (lf 891813892295540772) (lf 66527500738633) (lf 66527500738633)) (lf 3539315)) (node (node (lf 6778363941) (lf 8486457142587358347328) (lf 6778363941) (lf 6778363941)) (node (lf 98530627489893313900199942) (lf 6125057697579801018376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108019663920054450) (lf 891817192172601406) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 102263641866298))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1035953265466703958) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151126) (lf 828755799320117260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162395)) (node (node (lf 1220629) (lf 9150566939844758159404) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 1103509462792863776) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772442787) (lf 8560081966206000955414) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 103364831641740) (lf 864793388808405050) (lf 103364831641740) (lf 103364831641740)) (node (lf 106115691323553) (lf 6493920521460625080328) (lf 106115691323553) (lf 106115691323553)) (node (lf 109412288167125515646877738) (lf 7969786164642314584102) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506557)) (node (node (lf 30239724199971) (lf 8486529200181396406336) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781943) (lf 7305793463174249873470) (lf 16577781943) (lf 16577781943)) (lf 1035933476740448320))) (node (node (node (lf 4899086345) (lf 819749696624312364) (lf 4899086345) (lf 4899086345)) (node (lf 16040468655) (lf 1117018059967332448) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 8559964871516177481748) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 12282224791) (lf 837769592691966006) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 1103490771497566246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099005867797004484) (lf 8560172040397571784730) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3440987)) (node (node (lf 12819095707) (lf 8486457139288823463994) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 7010438362724686807048) (lf 13356277955) (lf 13356277955)) (node (lf 16040943847) (lf 7969876236634862157862) (lf 16040943847) (lf 16040943847)) (lf 981879286095626284)) (node (node (lf 7046733833) (lf 126450683002952) (lf 7046733833) (lf 7046733833)) (node (lf 13624713357) (lf 8560081958509419560968) (lf 13624713357) (lf 13624713357)) (lf 1007709) (lf 126452897726536)))) (node (node (node (node (lf 1138821) (lf 125351037157387) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 1026937269984608340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981901281160872082) (lf 7453376393276635529224) (lf 981901281160872082) (lf 981901281160872082)) (lf 3514795)) (node (node (lf 11610988677) (lf 8486367059599694495788) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 1103500665089097736) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 882806691967041556) (lf 53332690034767) (lf 53332690034767)) (lf 3440955)) (node (node (lf 972865490509791368) (lf 954863182332723254) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356244535) (lf 1103512763743715396) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394278) (lf 6494001601647080685604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)) (node (node (lf 12013838499) (lf 9150639005135377612858) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 6125039683181291503624) (lf 15369674949) (lf 15369674949)) (node (lf 679987) (lf 972878686393663536) (lf 679987) (lf 679987)) (lf 1035927976698888203))) (node (node (node (lf 872488965) (lf 126450683084811) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 8634112170965712289876) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098997070630109332) (lf 6493992581253686394892) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260687)) (node (node (lf 3288473613) (lf 8634031084182186917932) (lf 3288473613) (lf 3288473613)) (node (lf 20669825044) (lf 1103509461987557396) (lf 20669825044) (lf 20669825044)) (node (lf 7181492323) (lf 8560027923010472411158) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 10805797005) (lf 9150566945342316298294) (lf 10805797005) (lf 10805797005)) (node (lf 12819325111) (lf 7010393326728413020168) (lf 12819325111) (lf 12819325111)) (node (lf 15638257893) (lf 7969885242734605287460) (lf 15638257893) (lf 15638257893)) (lf 3424633)) (node (node (lf 125905692565667) (lf 105559559422016) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 7231862342004387381256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 972885284000301124) (lf 2023543) (lf 2023543)) (lf 1035930177937129530))) (node (node (node (lf 13221798021) (lf 1053968765970890854) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1026940568519573594) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 7231916387398939181068) (lf 48934106603593) (lf 48934106603593)) (lf 3326235)) (node (node (lf 14295408787) (lf 1116987273641721900) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 101166076616740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 55531981545509) (lf 972878684648833046) (lf 55531981545509) (lf 55531981545509)) (lf 3375445)) (node (node (lf 4228128799) (lf 954865381221662778) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 7453151213295266594824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130857656139978) (lf 891813892429758502) (lf 130857656139978) (lf 130857656139978)) (lf 9060401163)) (node (node (lf 1035923583015338118) (lf 9150620994035402981440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532535098123534344) (lf 6494019600652427411464) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 206716307161176) (lf 7969885260326791331908) (lf 206716307161176) (lf 206716307161176)) (lf 1116998270033264704))) (node (node (node (lf 106507) (lf 9150404810258172526636) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 9150621013826612281444) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961290) (lf 828753600833699860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440941)) (node (node (lf 10805764233) (lf 9150422830154240180278) (lf 10805764233) (lf 10805764233)) (node (lf 103916399583387) (lf 1103512761730449446) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 8560027928508030550048) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 14966841503) (lf 1026922976333447226) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 7969669054559328321544) (lf 13624729795) (lf 13624729795)) (node (lf 1958063) (lf 8560181054193896308774) (lf 1958063) (lf 1958063)) (lf 1035922479140667403)) (node (node (lf 1333122667527831560) (lf 1026940568519524424) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 1999036) (lf 136348770959432)))) (node (node (node (node (lf 1138823) (lf 136347495612427) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 981901273442500692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 8781541966586139164680) (lf 51133264076869) (lf 51133264076869)) (lf 3211529)) (node (node (lf 647185) (lf 94563771940908) (lf 647185) (lf 647185)) (node (lf 417811) (lf 1103512759717183496) (lf 417811) (lf 417811)) (node (lf 12913148743045081579550) (lf 1071957876316946452) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211583)) (node (node (lf 1269787) (lf 8486457137089800208438) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 1103509465611436106) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870067985174806694) (lf 8560036937906308562980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211631)) (node (node (lf 15235080355) (lf 105559559307328) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 7010483398720960593928) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007251) (lf 7305793455477668479024) (lf 2007251) (lf 2007251)) (lf 864793387331960843))) (node (node (node (lf 4630618117) (lf 136348770959456) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 1026940568519524438) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106587207) (lf 828753600296828940) (lf 48934106587207) (lf 48934106587207)) (lf 3195157)) (node (node (lf 1543675923) (lf 1026915279752052780) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1103500666028621846) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 7231871356900223533078) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 12684845197) (lf 8486529194683838267446) (lf 12684845197) (lf 12684845197)) (node (lf 12819292319) (lf 7969624018563054534664) (lf 12819292319) (lf 12819292319)) (node (lf 136355080093924) (lf 828755801064947750) (lf 136355080093924) (lf 136355080093924)) (lf 3539321)) (node (node (lf 1026915284114751620) (lf 981890278326222912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457193447558) (lf 8560027915313891016712) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798679) (lf 999907981276201030) (lf 7986798679) (lf 7986798679)) (lf 1116994970222805003))) (node (node (node (lf 319495) (lf 1117021358502264843) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 8486529214475047567450) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 1044936278015803404) (lf 66526426882121) (lf 66526426882121)) (lf 3244321)) (node (node (lf 14295408773) (lf 8634112148975479734316) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 1103492970386636836) (lf 16711622839) (lf 16711622839)) (node (lf 13134568226422340206660) (lf 7453376400973216923670) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3490133)) (node (node (lf 4228112407) (lf 1026922976333332538) (lf 4228112407) (lf 4228112407)) (node (lf 869298094524989600) (lf 8781316786604770230280) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1071985919098699946) (lf 1044936279760633894) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 837764092583575563)) (node (node (lf 3288653861) (lf 116554675683400) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385788735498) (lf 7453250292487068925960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1121531563521933528) (lf 8560289157077627813956) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 9328836680))) (node (node (node (lf 1155211) (lf 8043618180232095678508) (lf 1155211) (lf 1155211)) (node (lf 3288719405) (lf 1103458883646619656) (lf 3288719405) (lf 3288719405)) (node (lf 122610245066955) (lf 7453232284685629177876) (lf 122610245066955) (lf 122610245066955)) (lf 3375413)) (node (node (lf 14564139159) (lf 8043645207327418089526) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221098) (lf 1103490772168654896) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61029808365639) (lf 7231871362397781671968) (lf 61029808365639) (lf 61029808365639)) (lf 3440993)) (node (node (lf 1297071879269629968) (lf 981886979791339578) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235375299) (lf 5903651732698609958920) (lf 15235375299) (lf 15235375299)) (node (lf 16040927409) (lf 8191327237512327004198) (lf 16040927409) (lf 16040927409)) (lf 1053936880133685292)) (node (node (lf 58827831894059) (lf 125351037239368) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1044936277747367944) (lf 7449862223) (lf 7449862223)) (lf 16510730462) (lf 116557293027412)))) (node (node (node (node (lf 1204363) (lf 1035947767908483083) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 9150566961834990714964) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731908) (lf 8560262102494514708488) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3178765)) (node (node (lf 1302667) (lf 1035922479140896812) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 134702523580428) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457348696) (lf 7969885233938512265236) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440961)) (node (node (lf 12550660251) (lf 100062001283126) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405487) (lf 5534653800828964536328) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274597) (lf 7305703376888051138596) (lf 7047274597) (lf 7047274597)) (lf 3359091)) (node (node (lf 1351717) (lf 954868679890862144) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 7969714090555602108424) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 8781532981377116962864) (lf 2023603) (lf 2023603)) (lf 954865381221548043))) (node (node (node (lf 9463472261) (lf 1053967664244621319) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 125351037239382) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 7453232280287582666764) (lf 47834326425623) (lf 47834326425623)) (lf 3211543)) (node (node (lf 10403111059) (lf 981879283209945132) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1103489671180615706) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772475619) (lf 7305676347593705472022) (lf 15772475619) (lf 15772475619)) (lf 3457353)) (node (node (lf 87971266199692) (lf 9150620988537844842550) (lf 87971266199692) (lf 87971266199692)) (node (lf 175926223028272) (lf 5534689829625983565832) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076801099) (lf 828759099599880230) (lf 61030076801099) (lf 61030076801099)) (lf 3391869)) (node (node (lf 3691307043) (lf 1026926274868412480) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745223) (lf 7010510420318724866056) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712130791) (lf 1044953873154637912) (lf 16712130791) (lf 16712130791)) (lf 105562176667712))) (node (node (node (lf 1368199) (lf 819749695013699628) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 8560199054298754662412) (lf 66526963769417) (lf 66526963769417)) (lf 3408169)) (node (node (lf 10256777031044682629126) (lf 837769591081353270) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1103512761596231716) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134568226422339960868) (lf 8560262110191096102934) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3490135)) (node (node (lf 10805829783) (lf 954865381355978810) (lf 10805829783) (lf 10805829783)) (node (lf 6644342851) (lf 6124994647185017716744) (lf 6644342851) (lf 6644342851)) (node (lf 1957999) (lf 8560145025396877279270) (lf 1957999) (lf 1957999)) (lf 954857684640038923)) (node (node (lf 7046832167) (lf 1117009263874179144) (lf 7046832167) (lf 7046832167)) (node (lf 129207314768067) (lf 7231916385199915925512) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007723) (lf 8560289158177139441734) (lf 1007723) (lf 1007723)) (lf 9060483144))) (node (node (node (lf 1155085) (lf 8633913990591875072044) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 720650715424620552) (lf 3288702993) (lf 3288702993)) (node (lf 122060489244826) (lf 828755799856988180) (lf 122060489244826) (lf 122060489244826)) (lf 3506485)) (node (node (lf 12416360585) (lf 8633941017687197483062) (lf 12416360585) (lf 12416360585)) (node (lf 855786745484361882) (lf 134705745166440) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798918) (lf 7231916398394055458848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 12953329823) (lf 1026922976333529146) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692805) (lf 828747002958528520) (lf 46734143692805) (lf 46734143692805)) (node (lf 1007735) (lf 7010555475006696325162) (lf 1007735) (lf 1007735)) (lf 837769590141796363)) (node (node (lf 96218878664867) (lf 1035953265466703944) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107619411) (lf 7453340364479616499720) (lf 6107619411) (lf 6107619411)) (lf 3162371) (lf 1035944471588290644))))))
set_option maxRecDepth 524288 in
private def p26093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb862f182e088eb178423a44718bc211c238ac5e11bf50b9e2f182e685cb178c17242e38bc60b8a381c7310e451b7639886dc8d0f1cc434346fb8e621c0a361c7410e4d19b63a0866c8c0b1ca430246398e5218e2314c7390c5117fe39c85fe8d4b1ce436146a38d4a1a8a34ac6a50d291a0635286808ce71a9433946638d4a198a0adc6fb02b51be637d86f88dd31bec37446df8df61b7a36bc6fb0dad1b0637d86c08e1f1c7438a470d8e3a1c3235fc71d0d7d1c1638e87048c0f1d2c30347098e961c3a378c74b0e111a6634c86f08dc31a6437046ef8dde1c6a32cc7190cb1180639d86008d531cec35445eb8e9217aa39fc7470bd51c9e39f85ea8e4b1d142f5471f8e8617aa2c8c7270b21194639285908c0f1c7c2c8415b8ca2056a005c60700151816302800a8c03180400545ff8bfe002a364c0bb00aa1b22338c14b0ce13a9602f8ea49d5f17847574e3780f638da718c07b1c6138ce03d8e328bbb16a42ee4e2780f6389a274c5ab09d1073602f81cc83ab017c0ea41d180be07420e7c05f039d074e02f81d2842f01ec10b420f80f6083a108c07b0421084e03d82129c0301ec700421580f608522ebc5a90bad10be2d6842e81d3017407444ed8b5613b2275c5ab09d510d62d68434886316b4218442d8b5a10b2219c5ad086517662d485d88bb716a42ed43b580c20ed2720c5bf1c813b661b78e149be3017c6f84ec184e602a2758c219036519c603880b902311996262802a8c831c74338462b860e0902249c6670e5219040aa8057056e3ac204ec6670cca1ca439d86410c56027406f43b780c20eda04ec4930139380e2b485fc8d9b1a6436646478e72191a236c0b701b911a603d8e0280d711b42348e04807f00fc035462f8c5e027273fc0ad1cfd39ee02b8ec0810b39ec042463b8e3218ea76bc33d02ed3b5615b86089da71abc30a46c58e761b12768c07b04c202a2305c09d0c16037a767c02f01093b3627e85648c6302743188ecb8dde1c6c2b246338c660272764c05301bd3b1e18781768c5318a404e497b85be1504235897a8e431d0439085909d8b0a2c1a94ec380a600cc1e480689d8302ec0a9807305be0adc08c8eb11d7f19d432546038016027430186008d571ca43554ebd836a06e475dc18d04891ae634c86b89cf739ec04e4eb9808e08d475bc18d03653ad6315809c9d6718643114eb1817603720fdc2df03f53abe24283ff091a11c2756c091048d3aae13e83428d1b1d0434643b180c20d9c1d84ea984760a32753c72f0d3d3a9613181cc9d471734750c5eb0e5a1d0439f4e9f8cfa198638e86608c1f183c36b4e9d9c5a1282372c7410dc93a6e2af857c8e5f1cc43974e998c620272368c7410da13a5e14982aa8d170cfc309c6130d153a5614982a89d27146c6ff4e9185260b8c345874b0e561732747c3fd1c093a360fe809d0c061992745c16f01513a260c484fd03911866394861881c7015404e860b01c53a1e3a5868a9d0b0aa4741ce5f0b99188639d86209c0b16442f58e050e3d3a0639d86649cff052c73ec09d010639ee31487390c3d18b6316809c9cf302741d4862d0d671ca4359465d8cba1bbc35b4e7786c211041d74e7581761822739c0431c1d39c603e80a89cdf182c04e46098c12027233ac7290c81182e32087290c591826304862e850b027431882850c1619d231ec7390c7939b604e8e6d0c29193602f82c30399190e38c864c8c13182432180dc8d93054c06e46498e761922357c7390d5d180e39d862a8007046c324864d0c06182431586c9013a000c1e946378e7618da0ddc07b03750f8603e83e08e231d0438841bb84d6084a0dac1b5002606ea095c079017e04aa736c7390c5139ae00a8029036539a60228e0e8e7b1cf42f54e4b80f204aa344c56d0bf118463088688832f392c3454195832a065c2d34e678b7a399623185a905b2176a307c60f0e69398e1848e618b5a17ba721ce430d15397e39686798e8219e2306c72f0c1a1a7c19f4e5d84ea0cfa72dc5b70742111272cc5c11caf16a416b85da9c8316a4720469b832200aa309c6130d3539561a082bd0d361a0e3a586829ca70c142f74e51860a393e2d485ee9c9b127c36887410de919ee33d83410c1a1a7a725c74b0ced385e2f58e170cf539261488e47838a0aea391c7230b211b4e39886d29c8b16f42fc46e38e961b8a721c74b0e55390629985d69c7f111471ec6cf0db71d2c36d4e3b85f20bec15182109c731cc433d4289851202a271bc19b04da084271ac5951c1138ce135820e9c6309a41084e2f893e38b639787310ded139e2d584e69c57113c714c3fb083d389e0c68233041d389619182f89c4701f41b783e09c430c0c17e4e1f860e17ba70ec6b51c371c643214e198bd61c0c70bc7310e8506460c781910b4d385603083b09c27058c24d45dd8b7e1772708c5a90b7a176a1d9c06106ce0eca707c05b00d538362f5833f0e7e1d0434e4e0b861617ba704c3090bdd381e2f586e31c0b1d2c39e4e0384da084a700c193041d37fe2e684d91bfb1cb4380c7410e0137ee24284709bf316d42e74df7880e10240154df58b0a0aa26f9c5e305320c3c1704df1832609a40ea4def890a178424683ff08dd37b66f6845508ae265a6f6c99308be26ba6f5cdeb1206117c48f4deb88aa115c4834de9838a07aa6f3c3a10799) (q (ReplayFast.packedGroup 6 0x3f3e14882aa9f9b01dc03c80d5028918c61f886309f9707640eb8bce9c2f385c74a4fc98b5617ba7e3c72d0cf23a527e2c4ad09b13f0e1fe84209f8301f403c8fbc9f7f108415586d98d021b627dec40509053eee184807700f206040a14fb9801e00840d94fb7813e007c0744fb5860e01dc007807b0042387c7d9cf17048d3ec61238faf801e00840dc46938d26151215ec2bd1f5b18442e64fab80fa01ec7814f9f8bc63e7a7d3c5b51f4d3ea634686849f4f0af42e786118c221cda759c02f00d23acc38d4fa583020d427a6cf4d083d3e8e1348193039d3e861318f9c9f3f156c0f9873d1d0e0b820ccc1990336169a7cec18b039d015e02b81830bfd0d361a6828c9f370fc41b084fd075d0eb627e83ac9f3302ec3054f9780ea0fbc3144f95815e02d45914f9382c202a27c8c261045a3e3e0c6820e9f1b14846f28d7909fa37727c5cdfd0b993e2625684dc9f0f3dd4054807905f93e167508df899b7336c66e84f319713e0e127825318f53e0623583d29eff15041ea4f7d82a602ec08c4f7b84ca0ce27bcc26505193dde37c873e9af7351c6bd80b307e2182a744c03b1d113dd603d8f7384d602a27b8c5511c45182e02a860a9d7f054c08c8ebf01bd3dbe26085c70b4d3db61268185043607f21d4c3f509e20ea205fc165017e03a2737c14d1cde03827b5c2f51c651096244849f0dea1bdc368872f084a10841dd85830b953da671c869e9ecf0c7414e82f69ecb02440a34f63895613627b0c3fb089a1082378c6f10dfd3d7e25586069ebb170429a85d89eb710142164f5986de0eda7abc6fb0e253d562d48e0a9ea7175c2cd84e89ea31b647a7c2910d020aa27a6c6d70e7d3d2e24284a09e9310142174f278ab23c9a7a3c40508653d16048812502893d0e202838f08653d06392870f0a8d3cfe1c784ea9e7b1a3c71c8e969e7312e42a74f3587ba11f2792c6f5093d3c8e092847e9d9f12f40154ea78e6a173a55ec72d0b9d2a8e06c8432953312f425d802a905f116c21080c7028e05c425342e585ca20ba426c287015120ee18185ee903f121c79248018ade02a23d8c5b30b9e1e3e75383408edf0354217475388a2214a349c70f0e490b963a982e50f620c142f785950b5620ec2ac855d109a1dbc2b4847384121542172c7530bd21e3c038807500de01cc400883b0ab21574426876f0ad20c2c04885f70bf217bc551848b061a0f74172881f0d261ba42394801953220043a985e900e201d403985ab0bde0c2c3b782930ab60b9c4268693097215a4374854f1e4a0f7440f4a998ea61e3c2d685ef06160c143b7855d0ab620ec426838f097215a427585f90aa209ac713475380e201bc0398753091220042d685ef06160c143b787b105260b9c79c86908ea71d4c038806f00e63b3c40f8f350f620c142f785970b32049454c847f157a0be424c826b1e453cee2f5857f0b9d3ce632081a504513cde25c84e89e6b178c03880730e7a0a4c74382e69e633a842e54ecf8bc21e3c03880751c0e3c942398801091616b42fd85ef061a3b3c7984f3384120bda798c07100e60c1417287b09e5f0c8c796c5690bf13cae14982e69e4f01d40398f2690a73a842e7481382e20d4a3e2c5f305f11e3e40985bd10a611542e2878f0b2601cc79587c51bf21cb43468df31ca61ec2795c8130b7a214c22a85c50b5e164c7954f299d5e3ca43734f2b8f1e3cac3d883010bdd3cae038807305320b9c3478f298e5e173a793c4ad0a8d3c961fe84749e4701dc0544f21802206ca78fc14b017611ac001431b85be0c6a78ec04b03713c6e0b180a89e3300d402a80ad010211b431e861e998f331c1e18cc29e2f16ac0dc4f15897e153a789c033077a0ea476980689b2f366c6d083c71b2d366e1de83c11b353c460ab82b701b9196e39d865a951b2a342f74665898e1992787c46709353c362bc85f69e1717142fb437386e60dc42d34c5f8af6317a784c6430c4a020a783c05d02d602a2782c3490bdd3c0e2b485529e03121438f4eff82de0ce277ec2df02aa046277dc23d0bdd0c8619080a89df309947454ef782de3b0277ac35b074d3bce18282fa9de305ac02e8ec09ddf05e404186210ca93bb625c85549dd718e43114ee98c6e0332773c64702353b9614982e09dc70ac419c4ee18ca605dc76fc2a90cf23b7634e833e9db7037c70d800a847f08fc2f74ecf9d0e1cf2764c2b105b53a4606f863d0c693a2620d80cc9d03037c75f811a9cef05bc24d47498e920ce26fdc01b03651d2e30386768e9309cc2fb474789ca0e5a3a2c6df0ca10db61b3839686d70db41b585a68e871a0c33b47418c2e1cee31080828d2f3a0434b4739827617ba164c2c90b3e0b3a32ec65d075102760ac809c800701d4001408580de0212398c5b51d2107ee03981fa8e530164744472787de39da236c14d08d900fe02d803e8e470184054471d829a3b2238dc06f1d9d1c6602581b280d3014c03445498bbe15222a3c5df0a8d15162ef85448a87177c2a144738bc211ca237c5e108dd04660388118811301bc04441fd80e607f208dc07102350476038811c875701641d543a980b20ea2040c06f01010f5603a83d4874f01641d343af80b20eba1d6c0590759072602b81c881bf015406f40e180aa038206ec05501b90f4e03a83d2810701bc041408780de021a1ebc07507ad) (ReplayFast.packedGroup 6 0x31e463ec57903ba322a63dc679055d31de636806100be31d428ac1e11941144628a859b0a2131b66128c6c98e715ec643805f03ba31d2636c05f00c231d4635c57b03ba321a612c3bd0ee62aae00e800d0b5a16ac1cb8aaa8ee715ec2ba805f0ee631cc0ee8c848ee715ec1f183e90bde0c143b9830b18f91dce02f8c6d184a0c2c02f8c7b18ee029400d820f0aa631ac10e85410ee531f663e81dd191931f663e81dd191131f627e825d07ea029400d83610ac614e42a0821103ba31f263fc0a500c2017c00d908919222aa463783bd0786323c64a83e30aea324c2f78c9707da0d8412e84fd0ac614e42a08c7f211b085c1818210a113422407e908b15fa04e42f7508b859e41c26dfcdbf07960f046dc4dbf9b6a0f0c6df508980ba016c08a82cf00c2119421590891b6336c41e483bd1b7136c66d683c31b61422602f857b210a0ef46a6908783ba36223a3c01d001a1d1a3c1c6f30f054216030805f1a9e0784818857b1b71420e2158464a103033483fc41108c941f62729028a0f701bc01780830c46187c33a86290382037283cc58f0b0a111283bc3dd0a9d41d611e828ca0e70adc12d8e6ea0e3117c2298814a0df101424d506d859e1192819c5c320653e661b083d29803054c7cc46cf814600647298e4a88e30ff420f86cf0dc63a1c238867102ee0c44170478d80be016c5e3805d16de17142f885c30be6411c3c68c00a0d71cb4834c6790551419e0d48e949fbf3f7c2e85065835a157426f4eeb81063bac066506380b601745b28153029a2dfc0988b94a0c309741278bf90aee2f6a3e1c3fb0f86396a82fc48909414176030805b0a4a0e8460a505b852206942ad9000a05f0c14817505987f6396a82bc53320711e3615b878ca0ab170416a85d8a0a716f42ec505185b2384276fc2911dbd40fe29a83969e270d6c789503b83522e9a7f9c06100be016c5e182e99a26078c6a242cf859e40ec7f9903f05ae410c82782e90146126c20287f10fa2114c3fb42e9803616f42eb85350b520294051801d093639042ba85ef1c8a0ce417482ed0b4e120c1ee84c8a09f413c3ef844f1015413e22684590fa941363a582a8a0870b3c821504b83ae07645f250499fa20aa2821c5bd0bae017c02d800d003614d40dc9043178e3454822c57b03c6351a821c00d003616f42eb8535037241140ec9042a08b016c5da81dd2089411e030805b184213f4608504380be016c5e3800d003615ec8215045801a006c2bd853503723482821cbe503ae409c5da50418d520e0281fc2d920751e1616b878503ba076415b82b51dbd40f62ba85d69fe716f41678ff30bad40ee1678e10a07320440e28784a06f075c5f35035861602441244f6586163d92817c12502811e2602b87890c5140ae1868e449c9b017c02e832f053a0b4271ece4d083d1f0e71e841e8f07017c02d8bbd205634fa379c1dd03b2346a167c5bd0896118c37985d9059e3fca379c4630b7a112c030805f0baa0b6416b810302121bcc817805f00b61e0c3f3882d0ffe20443c6848907f616ec24f86f50dee1b4436e841f088a0eec1de8bca8f07018402f805d0f061f54405874f0fe21e143df8525091216e41488cfd197a35bc63c849f02ea05cc05b839f0dee182c3438789862a0aea3c1c7890fbe1f442448783093d1e26030805f0a4a0e846b7478387f61bd437b86790da21b7420f8e5b06f21e0414882a9033e06a427687e28de740cc3e181c50f021e243c286f30f0540ce030805f205f15b428a47c3905a1ffc3c687c309120a4424f86f50dee1bf433c86dd0d460aa40eb833f10220fec2dd82b7088d40b6030805f1a4b12dc28942cfa05a16f42ec85330a6a40a400e800d072e016c81982cf0fce1ffc41c837d17da076469242cf803a00341cb81c5205e0b3a819c06100b62fbc0ec8d26a05f13f481942cf80be017481782cf0f0140ce030805f00ba016c6d983a10bea0b3c3c2503180c2016c5f78d8b83ba362a817c05f00ba1f543e887df0fce1f8c2db83fb091207142558781065e0b343cc828f0bc61c84792502d8b7a176402f805b177a15ec29a8d3f205240ae0f18d10a053003400d81b88e8b16dc3a28e5a8de712241fd8e5b093e1b6c37950278a6a06e2812c05f00ba0c9c1644fb38bda3eca72ac15302aa39520cec5a10b4a0672811c30305f140861ad83b9074d10c600a801d004600a46fb84308aaf12fc2ab501f8172046a80ec5c50bf1406e12980af0c59406623c8e4a8ac70f542b186ef0d95405e1bb85a6839309540e45015818203a2740c15301763a02384c7090ced3d9e1808f66a02715b4808c5c30bed3efe25684d68b07160c2c28fbea01f05847ba500d87ba0faa805c30b01220912804c55d034e09f41154db39b662fe41de8dbaa00f2ef46a683bd1a9d4016383866303d5400e69b8d510a823562800c71f1c720aa2251c48b09453ffe2dc84af1c093ff618686898b861a227fdc221188d3fe61848e4e9fef16fc2ec4ff586c2180a7f9c5750bed3fc601081cc9fdf3ddc2504fed9c0e3aba7f5c55d1fd317ac3408fe88ca3194436b841e9fd306b474a4fe78936380a7f2c49b0bf93f8e2b3857c9fc3157c18685f89fbf1cb433c8e969fbb0aac7edc6810e6e173a7ecc55f0bf13f5e03b800f00f600840dc82469fab01dc03d82449fa713647e8c7050cf9))) (q (q (ReplayFast.packedGroup 6 0x31b638c8c6d07860f042bd8ca498db018464f83cb0af6328238cc0bd18da33a4030805f00ba006c38c857b0af2144468683c3078235e466f8de5088213f44084d0d80c2017c68683cb1a5e07646b64d0d80c2017c69881d91add33a6030805d00b633a407d857b0af234346088d7196d62e6c21d849d1015343602f80610a22017402d8cfb16de2f1c8238441102133ee02d8439077e202c24e8ba299d3018402d8bef17e60efc2bd8bf698db01842f78c0b18da15ec6538b11078e2c1a653c3bd07860f046e94c978882202a642cfd109bd31fe6058b0a8e3308e438c4c7d84ea07747f94c6d80c2016c5478a8b07722a22612c5bd0bad302e00e800d0b5a16ac1cb4827824a0a7417c478d8b8a39321b2c4871f850d267ed8e96817b02f41b283490887209c416434986920d942218c0b0f1a017c02d8c25177a15ec2978bdb03ae40a45d64c258886040c1a44c0b8f1a0b3c02d9083020620c65fb83bb17d91e3616780610f1a040c8418db08f1b0074006878d085614bc1cb478d877a017c08187519a9a15ec843444386ca02f41a48443078231f4413882d18fe40ca221c0bd059e20cc02d8443206620b42908c25183d110e3a88365017a0b3c419805d00b614646128c1d16de31b4413882d1016110c3c685cb0a32018402f872d0e0220c42b68516904f0e84405475186ca02f4167883300be016c3fb845d0ea22f1c6428c0b07760df460f8c97104d321605e82cf10661fdc22e875106ca0074006839700be016c5e38c85192f15d429790471059321602f805b178e307c81984f510591d4605e82cf10661fdc22e83650ea20d24030805f00a2007400683c318fa0e5c2d58c831b7e35e4819882d07d23e341cf8c630af200bc2f78da501f604d41278d0d1cfe33a2641c74709ed31f61e183bd00be374c6b3857b03ba366a1b2c0bd059e20cc030805f00b60d9463e87f708ba41b46088d6d1b9e0f246428ddc98fb320c1a48c7d06ca018402f81031b62353c2bd8d8a99070d2463e806100b6040c5f74c7d86ca028c0308c251bb641bc2164365817a0b3c419834918fa1fdc22e8465059e20cc030805b182231fc1b28ddc98ff017c00d8c8a98fb02f4167883306f20e3c4138527184a0f3435e86bf0cf21ccc2e58c778b0a0aaa612c0bd059e30944194c738e5a19e47e74c2588ae202a1a4c0bd0692309402d806118e62d32612c06119420b3c41983658a4240cc4164349817a017c1a483c306ca31e4819882d09fa2d4e63e8ca686cb30941a4436383ba320a15cc06f00ea2c741f38b4e81c713f412e862d0d660ebc004836506c6038c15c82b50b9620e6303872a8693016c02e8b3f169202f41a48b4302122d4421e880a8693016c02e8171021e016c5a980bd01460b3c3a8880b093611941d08405105a0d24219483186f212a427084bf104e20c42ac84d68693017402d8b3f029a017c5a280510ada0f8c1f48b57169e2c7412e80ad0c6102f6051806100be017402d8051017a0b3c8458349169a2d2459f8b5316a204245a1814d08ca126c233840508660f8c1f4838f169e2c7403a83ed06c220e41e980ad0af615d43668b471f0618ca003c05d00b62cfc0a6805f168a01845a680510af615d45a38b571f0602d41fa84fd000a0ebc00380090c15001635a86b31c3618b400280de9073016c02f8b4500c22d345aa9033084b13d441c88508693422c05e806100b60d245f7810318210d261679071059e02f41a4805f00b610945de8bad18fe2fdc2ba8bf909fa31dc2979028884b02f4167805f00b6040c5e38c970a320eec27a8c0b206621442128839071e1ffa64bc349017a016c5da805f178e0b3c006801b183e15d40dc90470a5e31da647c4ad0ab2136263fc05b017a2fcc16783bb21062fb21a4c0bd00be016c63f83490af232341df81db191d324e25b84e8991f017c02d8bc702062ef21a4c05f00b615f41a48bbd03b62fda1a4c103069120e6290852710710d2602d83490bde2a541df8a8e86930d24052830b0519323681b8bca98ff02f42bd8c7f0206321e02f805b177a075c5ed4c7f817a15ec16780d518fe117c22c880498ff017c02d8bc703ae2f92360c6c10e6931b6051805b085a101424d8c1d0772303229fc0711cfd02f629f80bd020631fa05ecc6d0a32321c1e080bd0ba21cb433c84f71913067c15744f780be13da575c4ab09ad02f664383c1077a31b429f8c7f059e017c00d8aeb10a202f46448c8b89ee139478e4c898aea3752575c05f003614bc78e84f789ee076482244f79a2a07742bd8d20817b0fd42af82cf0eaa0f041de805f074213f427b84fb1ace15ec1f18d471ae2094c02f8d470166017465d8aeb00a203ec67d814d1cde35ec14880bd0e960aaa643c2cf20e231b4030805f1ada32162bd81dd1b4131b6819853f18fe31b464281030796018402f81e11ad93216167907100c2040c6ee4c6d8a7e31fc1de83c3078231b40818dd298db0f041e1853f18fe040c63680fb1a1931b61e082cf18fe14fc08183c307d2318c05583e31bc20fb403a805f1af2378c02e8c6d00a231dc1d084fd20e637942fa8dcc98ef214421280d50ffd31b60818cde8a7f0b3c02f8c6d18ee0ef41e183c118f2326c1f18ca307da0d848198c85194e097427e856310a214ec29f84250ba21ffc396838f0e02135c41c4c8580be) (ReplayFast.packedGroup 6 0x5340a5814f02a232e46548cd319b22ad41e682ed08f6335c2fa830b026e33741078553197e2d042a0903319b6212a55ac0bd029a01740308ab50bdd02f600c8005017a2cfc5a14b458cea02dc23681bf0c092d0e0638146967f01841f485ef0b5a16a458383c708ca2c4205ec019000a02c401880a50146018402f805d00a2003400d8b3f017a2d0c2bd8b41197230f46a2871918fa05dc311833b067a19d40d98d5b08da0c0c7714b418af6018402e908503ba07645998c5119862d048148219060e14d47648f1896870064030805f168a0f245a18d6e968b2cfc05e8019000a02c4018806100be01740288b45197230f46b780b70e323bac0bc8623091219d438e846d03ce0a441548b478db238aa5a2c0191687018484281dd03b207845a08da3047234c25a0c5ed00c22aac3b98d1e967f00642f680a5210a08fc5998f0520e92cce63e8061166502f600c8005016200c432a862100c217b405e8081043242143b98aab18fa2cce7f98b1d83b2347a555c00d1bf51dce0528f05051902f6030805f187a07740f08c510af6317200cc05b00c201745b5800517de02f400c8b9b029a02dc06f87730c7d20660eb8be08ee7188402d806100ba2dac5cd80b700be2f0c54580c7014a014400d8f650ea22ccc1f483e5180e303c01d835d0eaa2f54729820e8eab01cc0c486008ea300d438cc0ad01050066030805b003204246084019a09e031c38c805b00c2017400c8b330896031c087805b00c22a2c39c401980b6018402e8b6b016e00645c281531d221afa00cc03500b6018402e8b6b016e017c5e180a50146006472580cd0c6a18e431e86231e22037c5fe8093029a0bd40408b9b17aa086410e834d17c11c662258f490fe11afe01a80cc8d7703342e9c6390c9508fe006801b047e06ca1e7c035057302b477540bd800a016c030805d16d602dc02f8bc317de2a2c02880bd182204245cd814d057214642ea85750af60f3c60b8be10d7a1aec35f825d016a19e436d87330bde17443aa85d3056218241fb81d720f20aa22e9c05f00c2016c5e1805d16d602940518791056e2ff41a287188573016c0308bef0572174a3a7c4e70e8f168421945d380c2016c60a805f178614b482e81df10a22f842bc85108573018402d8c1500ba2dac05e8c1100be2f0c16785d30916077c7868be081c706e40ed8bb0817b10ec003c45308ae0b3c419400580c2016c05e80e3000a0ae43a7874700b6001c0818b4a800f001c02d83bb02062d52003c05d00b604240818b3f16861104003474f8572001405e806100be017402d8051150e2d245f78bbd16ca2fb41f9883102b211041ad85750af636cc5ed84fd075e1ae43a78b2d027a17ba3a7c06f049e02bc319474782062d32393c24f04aa2f3a15cc0e300c2017c15c87271a9e040c63a47278e4e0f2415c80e3210a01840818c6b19411c9e0308005057236b4071810319311c6618283388d9f1ccc2e842b9877a0014030805f057214563a88db08573038c00283bd0786040c55587731935001600280e302060ae21b1c05d00b605440ac8b5a8573016c1b18c0b06f202f402e82b908822cfc1e1877318cd0ae605e8363000a302c1bc80e305720f0c3b985148d8302947828efb0519145615c83f300be017463c8c6707c60fa40ac8ca3184e0d8428a8f9b16a51456055807500be31e4052805100361ac435986c50c4218b41ea871b04aa14e410c821119010ae602d83f300be01740288b3f168a0ae41f183e902b22d3c58e83610a2a2d5427a87270d621b141e9846708d62d041e68109028d145602d805f168a01442ba857b16ae2d1c7cd86b320350f360518019060a392a1b1c0e3017a122c002806102060f8c64e83631816109c23e8463071e0de422585151032208c29385d10d820f3228ac06108d61b3c63443638206119402d8061169a017c63a85d50a290016002805b00c242145f7400586c6016c05e80051692016c1f18bf118161c645fb87470af6321c5d6471986c2016c02e8b6500be2ef41f9805109ea1c9c35886c507a611ac5bf81350bdd001605e83f307d2017c02e83c30e3233446ab8c5702b21104055800503ba3642002c05f1aae017466883e31b7a01442bc8dc504ba00147cd471986c61d1c2bd878286c7016c071806100be10ac5a48c9118de0f0c64a857b06c504e62d985ce81c71c6405e80e30e9e04e2548c5cd1cbe0aaa3a7c06100be1d3c5488b510e9e0ef463f8773173e077402f801b1916359a5cfc06100be006c6458d9696a31d3c02f8b51078636940ee8d7896a31d3c030805f15233684408c1dd1ad91d3e03083cb07822044405874f093a328407d8d0a90230f04030805f00ba10ec66181dd19711d3e030805f101631b424e8c7501f633e209cc0e30e32017c09c8d5303ba363a09cc06100be0f048188d4e81c7016c5a880e3150e017402d85ef02720452071cb510e3202f402f805b01c603ec3a7843919f6202c636849d171d1d3e030805d00b635c2071c06100be017402d8be518222dbc5e383f302b2110407181df183d038e3a7805b00be2f1c548805d16de018460880510a3215d407d8c21208e2e7c40880b51c82038c40a4b51817a018402f805d00b62d345a48b3f168a2d4422083bf16aa31b6405845f102a0b5c82b471980c2016c38c8c6d169a2d441df857b16a9)) (q (ReplayFast.packedGroup 6 0x18fc11e8eb4838302dc0e0429b8cae194c33a8629047b0e7406f41f5837e02cc00c805b0af607d42f7805b03ea0c2c3b941f5952a0eec54441bf837e00641e183bd068e02cc084805f03ea33f467b907d19d615ec0f18cf083eb06fc00c83c3077a0d1c059810903ea08f42bd8d08847b0f0c0848c0b0af6076467785ef04721dca0fac1bf068e02cc00c81f5021207741e18d0303b241f467641f5837e00641de8347016604240ee8cfe837f02c400c83c3077a001401883470166029400d81f503ba06fc1f483e5053615ec2bc8b0d1ba237642f783ed06c213f412e8563047a14e42a082111b0d0a6e1f283e9029a001405b801900a236746cc857500ea0fb41b08d9f04ba182475a8629056e0ad430081831dc106fe02881dd07860ef414d8427189e06fc0ec8d1c884f053405880b70af615e462d8dd907ea41ea14dc1dd078600c4605829b0c7e188438c81d9084e15ec2f78773047230ca213cc5520fa30ba14dc3e3181601440ee83c3016e028c05e846d0e3a3c4416782b107360e7423281bd084e0a6c24d84830bde110c28a8c4c888715ec78282ed18b10a6e632857b18a507d600c83c3077a00141a380b3029a02c4018844b016e017c028844309ee0f8c37e86a1188235cc38c8eeb07da0d84311861f0c4a19d430286470d4a18a432c80bd08da0a6c1ea83d302f207d424284708d430f8c605814d016200c405b805f0baa15d42bd85ef0ef21a8461a907f1dd51a8602f86fd016200c436086a08ef30fd41f68d748dfb01bc03a8c3e8d83029402f801d001a006c1288253049a35846218d3d1dd60bac20882171e720e5a350c0b10062017c0288eb50c421c6483e81e3185913de02f80511ad230ec2ba857b00de1c646b58d430c3e0fd41298628888705340588031016e017c02883e907ca35a45728d650baa15d4360807507da35ac6a182530383110c75a41bf80de02c40188051001a006c0df863f0c423ac404041bf829a02c401880b708da1c740e081bf07360e7430144438c6e42021a5c40f0b4d0d1e002834700320f0c1de8031078202dc059805f003a0034221834b088202f431f88150c6e0b643df80cd0f0a10446bc903f1acd0d2e00c844309ee0d1c1e080050166031c02e805b059e043c0b884a50dfa1a8c1a583c1077a31fc2f7434b82e20d2c3e5830b1d561de227bc833192e0b3a221c019068e0f041de8c7f07861a8422185ef060a17443d3872d052619e4154819f09ed110e00c86a12066110a350c019068e0f0400283c3016e017c02885d10e6a1be43508ca71af20f8c1f48de118c60fb41b080ab037a12940ac907a8d430d1c00c83bd0782017c2bd86a11b3607746b346a180320d1c1e083c30ba21cd437c8005018e028c02f805107d2320c7a4849b0d420e6c220839d1aee31840de84a48d4300141a38019078600c41e080b7018e017402d880b0ba2043c39a81710df2129425380bd09123ba431f4347800a0d1c00c843d0166031c02f805b001a006c827880b0fe2117c40a843505ae39041c781b9207240ec4064347800a031c02e805b068e043a28ac34505d90d1e02d8a8f01660d1c1a585ee868f016c00c8005068e2cdc037803502e22a3c02f8bc7016e0294028801b0a2a307470984670bde04c418583051712083c0a9901f17b2192c32181890cea002c1cd80de8a2b001401a80b70032110405e880b0f7e18fc31086370106033405784890686129c37c86a0868f016c5478738838f16742d282d08167006402d8061038e02cc4188ab50aea36cc1fa857b17b6017c5de9061000a2fb401d8a8700a21ce4596806f015e17bc8318e7c838f001402d805d01662d9405b805f177a2a1c00c805107d22cb401a83e317e20fb41b081bd172a145431f834702a6071c5bf451580de017c02d8bbd014a014400d86c50c4218043aa83d503062f4429c8bad042208641168081015e2f6a1a3c0b300b60144002805f177a01745b28a8707d22cb400c83e317e20fb41b081bd172a02dc06f843d08822fcc5fa90431c2611942028483038f04c42f741bd806a01bc05b814d0e3202b4311861f0cea181431481c701b902ce00c8061078606f405580b31b620fa462b40b3837a02cc0558019077a15ec6c483e9189506f600c83bd00c2017c28a81bd0af641f43c141bd981600641e181bd07c636f20dec0190786001402f8d5703ba36440ec8d2900ba334405b803100a201d41f68361037a18fc7888dab068e3414236814d168a07043164347814a0d1c705828c837b0174668805f1aae029402886010eaa06fc0de8d850c1208b40a68157051a34141a38daa869b017408940bd82b2110406f4019817a421400c40bd817a0064030834d167e2d2c4088da10796368c030805f1a8a076483e8d1e90232d2c59f80bd0032018402f8b3310220f2c5a6c1dd1add2cce1a6907d16652d2e08480bc969308840404b4382b2037259fc0bd167e0062408c06100be204259fc34d00c2017c0848d971022018402f83c703ba358a1a6c34d0af62cfa5a0c23915550d362f7830b014a0d3259fc06118162c4c1e48b06817b006403080bd167e3404030805f19f207842bd8d0a967f006405e806100be077467c46df8b66111436f8ea685db029405182ed06712ad600280c71097017402d810c817b006400280a500c2017c02e801b017a) (ReplayFast.packedGroup 6 0xbe417f83031c6d0d8e0c581d0868f168c28943458b4a0b32176c35b075507260c481c885d311441fd84488573171c25b850c8187030c80c429b80b63b0212ec18d036d08f6261802a846f14241db4235832638c20fac2e903ba2c720e0cf0b067106fe0df89a308a227120dfc44d08aa26aa059c2090481006600c87f708aa1fc200cc45b08a2202a003c2911c090016255851b0b9a1cb438087210bca135a001c05f00ba00640598003000a001c1e083c31976337c2bd81dd1989001e02e805b00be2dbc5af83bf16e631b421c8006800b00140018019037e0ef40fa85ee837f000c002805b00ba29ec2f74005800602cc00c800500be017402d8051021208d41bc83bd00760eec5af8b5b037e2dcc2bd857516c62dd405a824f07ea13f40e0813707ca2d645b6814b0c61070602d805d00be2d7c2bd8b63049e2d6c05a81bf00a22c7c1f58e7f03822d641b183cd08f62dc211ac0b30212017402d800300320014052805f00a2006c11a8b5f16b606fc5b483e907c62c7c5b6803507da0d8438c861f0c8e1a941e983d508ce14e41e68b590172052c73f811904aa0b7410b8b60846b0f0c11a805d0786018402f8237197a07640ee8caf1682331a11bc05d00be15ec83e823703b2078c658423780be017465581dd195908d602e805f196e33542bd81dd198107d602e8c0b1565070602d805d00be2d7c028857b16c6093c75a8621169202045ae8219155506fe052805d00b6006c039806f00e22d8458f8b59046e0bbc1074183890e0ff420f409b806a3bba001c347000a02cc00c81bf0006060c04d41bd8c1a174204dc10903820074006839708c606f4006801d072e104405b805f00b600d404d82b9171d026e01a807f00b6014404d8b9d07da08d411e8b931f2a07d40ac815717422e5c39d85f50e2e3b345d2423d80c2017c02d857b0af22e8c2888424846b093c12e8b930af22e920e0c1c118160de4084844b00c2017c02d8051071e08d42bd85790bde144411e809b14fe2e745d18ba507da0d8427a825d0ffe20b42b184890a763ddc253423d80be0184288803500de02dc02d8051171e2f145e58779179a0534056871906c213c47778eeb0c46187c18583050912181435286290eda1ebc14a83d504be3e7a11ac03500de112c05b805f00b6014411a8b8f17762f140a680ad0e320fb41b08eef1dd6188c30f8625091219d430286470d4a18a432c80bd052a0f4c1268470846b01fc02d805101362e4c7ca824f03ea056483641f580a200d403780b70e7608f204dc03500de02dc0a680ad01361c620e0c109037b02dc051805f00b601441f48b3516462c9c03a83ed06c205340de8b2b016a093c37e823d08821b1459c8f0f07a506f61b083ed00b6017c1f48b271816029400d857b167615e42f784f5167a09742b185390a824234594418387c6000a04dc6230c4219d411e80df01360e6c0de4003837e0d1c0598109000a02dc00c805f00b601440fa84430006060c0a683e503822f045ef8b31049e02d43a88621047907061f2814d016e016c028835b00760eec11a848b059e070404d809707ea08f43108719167615d459e41c187ca053402f805b00a20a6c5938b2b049e02d40e0429b829a017c02d8051015a06f40e08bcb1776094c38e423580760d6c02f805b00a208d4220839d167206f45e44235829a02dc02f805b01be18fc3108719164e2cac59c824f07e61bf20c1c18300b62e6401d83bb00b629f45d185ef068a15d41f28ba507ea1b041e682ed08f6109a0c1c0b700b6014411a835b0776060c04d8099012e0fd414d86a10eaa3b5c5d1857517491d5602d8be70aea2fa238ec57517991a8602d8c030aea301211ac0b700be016c0288bc117322f7c5fd824f029a02d419e871c800700641a381bf088607d40598109000a02dc02f805b00a2000c11a83ed06c2060c5e08b9917be2fec127814d016a3b520c1c0b700be016c028803b0d422e3c5c98b97049e055c78882b70c1218fc7ca86010eaa060c5c88eb917191a8601d80b700be016c028814d0d422f745dd8f11056e096c31f86090c021d540568183179e2cac75c8baa8d43053401d80b700be016c02880b50d422efc19e82510e3b0a6c0bb46a1816a0534028824f168a18b211ac05f00b601445ce8bc518122f8c5ff814d077602d412782b7183218241fa85751835000e00c8347037e110c0fa80b30212001405b80a500be016c028801b00062e745e28c0917c605341ad803b016a093c11e86490c4218043aa818317ae2ecc11a8f6b041e2e1c16e8f7c846b086411a8081166908fe1758e26800702cc00c8347037e110c0fa8109000a02dc05280a300b601441f683610d4217b41a283eb026e000c01d871d06720ac411f87730c7e11b43648b768ee7017c02d80510d8a18041ea85390ee61e0c0c48185174d1e0e02f805b1772060c5d44773814a006c11b82108e3b17b4729400387da02dc051805f00b62f045cc8bdf1706053405a824f00063c7c233849b18191bf60a680b50c151a8635083468d83016c02f8051171e2e4c5d18b771f2a093c2ea815303811a862f785158b5a13de2d48464888713dc221807500b60f9454644f7888601bc02d8a770bdd110e038806f00e6029402d801b08862c8459482ef0616083a221c07100ea016c09b83e5170d109e16385f6847b)))) (q (q (ReplayFast.packedGroup 6 0x3ca26d9c26d1fc936c62af902a8c6f18dc3584dad89160b3a6d2c0250052103a680c3231a01307e2e78fdd0e6e031c3518c1f02813686245849e8ea716cc3a94d99860a36626cfc48b2025367608b813e9b3738bc2e7471587fa1c5218ecf67046a171418e4d9999b2047c6cc4a538bc2177c5294d9989362e826c5cd0d0d020aa42c5858510a53626291852d13b528762f085df1439361600a808d072634126bdc2910b6a0aea52ac489090e29526b2cd65134535de13e833e9ae729541fe8a269acb117c4c849079226117448349b78912121c4db4c2f807e04324e9cc2f101a274c6b24d6b85460bda617cd73185e35aa6bac485143d35ce5068a2708ae275a6b8c0790042327a5b4c48516d135ae4fe844f1489359650a845313bd2da6757848d16d1358603c807b05f50a8e15182a50055340617d82f900f6167c6804bb3976633e26a1c32306a134f62f085df14c1343639b8f3a9a0b0f841f54d0384c20842680c3231c760bec67fc26d0bf133ee2d985b5123d33e619185fa99ef12345b48dee9987177c6614cf180aa39d25aec3f90b1e2d72253c5b308ae214a18ec31d094d33b60d282a899d738542894ce98b56394a3d7c5b50f5d2d765ae843299bf06440d94cdd822e11d265cc4631971336e0b8814099b30a7419782f899af06946034c638bc2318a668c489090a2872663cc071281331622286dd0dcd330e2d9885295572aac2bf858b1fb933066ff872d0b1a41a265fc58520912cf659e85d099770c343064cb981aa10d265bc1a9055d32c67e88f62995f115422f89e8995306b44614ca78b82118c72b426384c615f2652c8c7181624ba651c1ad17b1130e2e384c30b4d328652d848514cd32562d0859d1929327e17e82f904d6084264ec931090a24aa64dc5ad1ca5326622f89e4992f03542194c958396145a648c5a305ed322e6fe85ca990f031c7e74aab90a61c7c2c28aaa990712dc29784e698a712bc6294c3b98761db262dc55918b5320613e8e0c98ff288421288a898fb16a414e85c10b4d31ee2cf851292232444242891298ef229c24288a88c1b18342e64c75853a0bfa626c5591f163efa59ac275183d28f61ff8a148f97157436146c187f628f200ecbed0f9600741f08029189a15bc10883051ca61b042cc8b351f0d1f2e5f6801d00fa0c0c3e58b35066202a2626c01d00fa31342fe4c739c323efa636c4870912294a635c45906fa107a634c04f072d319e2ad873e98cb16c44294c6387fa3d3255ec2910e422af2630c45b126131760d68b9498b7156c4464c598b2616542864c5787f6181a629c3a10a42115c2e787330e1a13fa628c5b11d25313e14885b90c0d31361988c43866602a2608cc110af930fe27684e907263b3a61ec30d1cb92d665ac8a2098773f441574c3385ae3d72617c45108ba278a616c5c118352e465c88df8984f0a4483585ce9843173c39687010cf21db420e82ae97eb236c5fa889090270a244094c1f82e20d0a253c2d3094d30762998c1b85ae176260cc5bd0bed30462af8542974b16c45d24c0b835a301e14882a8980b0dd480b4bf58602393a5f7c45108b628fa5f6c305024a11fc5f4c5970bdd2f667a785ea8fff0a445ec45838b061ffa5f1c30d0bf92f660cf82a897af12dc29784e89767167c39d4ba58a3617325d0c32f173f17142fd4b5796ae299a360c6c10bf52e762ac86c2972f0ff41fd8a368fbf000c3ef4b958bbe12b42ac8b939c3213625c8c29120d52e3e74b82ab052223a25c6c4a11c5a172a551c39115452e261838e4e970f117c22b8a4296ff0c3c55a4b778b5a20ea5bac0030fd91eee00187ba96e3000c3f54b6f8b661eba5b6c5b71c092da63728f2496cb045c7954b6188b620bc2e84b5d818e0aaa00ec01d07c12d6e13a834296b311545074b57889a29225a5c5ab1c1520be39687350da21be441743778bbe12bc2d8872116950da61f0837706d2139a5aac2d30595109e2af842696a7116c2288a4296a3067c27547ff8b9e1cb433c86d10ffd2d3e83585d08cf719ec7e74b4b8e5a17325a4c72d0ba12d16361871f0e5a38e463b85cc968314c425b85bf0a192cfe33b82a893a7115422f89d2967b31ec3964b399f9e2cde7b48342966b0ccc3e54b338ab226fa598c01503712cb616d810c9647164c2f741979e56065c74a4b218a6a13a258fc37d1c552c762db8f5e95cb31cc6fc4ab58f1e37e2559c393036213aa555ce3905552a3622c845b14051f4600187d094ff283c22989d8906309b42be482d832609a410b48118b7a17ea406c45908b611344f5480b85b6383c08947cb8f9617ba3fbc5df0ab21fda3ffc4210b1e0aaa3fbc4ad1e811fc675085d08f97164c2fd47bf85b62bf23d7c45510a5158e1f885628f4f05b407447318bc61cc204dc0ad01350c6e12b831a8737168c1cd42e98b660ba214dc07705351afe05c86be875b0fd41d6478584ca3e4a3c1c0bb1d7d1de601a80808ee70c147a241fb84ae07ea394c2590e511db62ac8f888eab12247b0446d80aa11b238dc0ab0e351cee1808e24818705a4061423f84d608fa2a5c54b1c6d1c761348e008e3301c40398f2a8e2f09b405446c18b3e0bda350c1ad045118c60c581cc894f0a7416544718b0e17aa221c3272039109e186901c884b147c0d3855d1ec50f3613181d28757009400881b88737) (q (ReplayFast.packedGroup 6 0x115c4fb44c1890e24a21abc28906ad12d665f84d8847b130411e44b3871210ca250c55d0d9d0d7e20b84d8863b115422d88a485030de4111d0490ed9001e64d80068283156473a40cb8aba156446d40c98b32394a003c00719d203244648141144229942ad85df1886293c2438753147d03260a0800719d20c140648d010646045c0928ddb0196116c18e822305021a2446988c110d223441fe84af14150c7618e80c885030c14680811f00f20c8c2ad8e531082164c40085f88447116c111892b1b7a2482111ce051f09032e6748007060a032468081251c0a376c08b8a2b115628642ad873f0dd212ca064c141000e33a4140848908b603244698c4311820ff406582231b3221a2111c5df1bf2282c39684af0a7a1b944688d9f08dd032e46985df0ea622da064c14119d2001c14083050942310c6ed84b5107e210c52c80c9037e24e2064c3fd08b612242c180c9019616d46fc82911f0a282c39687370cf21b4437286a3180e060c11181a306be0d0c19f8c1f0c0a05d40b98315022e18b42478714896b12242ad845b034a362a250c4891392177c2ad875313610a061408c431c090a064558a2b0ab6177c1828c670dd20a0450c84a1122a336408b84b39d5e283a250ca2b0bbe416c45544918e3e38e466b4281860a049466c8a0f0f5e24520a0c0071ca233a41828a6711aa28b453884890bbe156c0a08d01022e049452d8e071d5e29220a0cce91ca22354538855b0bbe299c24483050e7e1ba40a08a5b050233646e98a488503235453884890282296c1fe82810bbe156c49d82911ffe1a2453742819396156c2ef8a1c8283177c244855b0d861a7439f86f90dae1c7c4e58847108a0c140928cd9149224ec22683fb0eaa1c0c06380cb019212cc25a81410c0a05c41a084a106860c5418b8491050218b250ec30d1901134e22d84891b161b0c63184d316911b3e0d68d8a899f15b480984cd9df215f220ec68910d51066352861e882f1c1436742ad9bfa1742003c417060a001c6808125055a294c18e833b083233ec20e8a43123e28d42ac84ad0522121c747441d800e0c74156833b060a340409284170832294c22883fb083a24cc4948559090e1d4a20eca53141612b44668c6d0aba3e1220cca531ca229b45228d7314aa24d420c84ad1cb9105e18280071a0204941568a53063a39445128a271152283450b8913095a33ec1ff841c855b001c18e83051a02049419182ad0912105c22d84cd099e22ec4928a3b0aba17847c244cf8bbe156425684cf07fa282c4318c5d0a361a244914a0b8b6a2af2267cf851239133622d8489060a340409281170b663ca4266855d0ab22312266ccc3118a24b40d6829105521a046864417855a1224003831d060a340409281170676394469e8419082e22f46518926882f12241fd8416883315742ac8bf4882f34f420b84ad1fda298220bc71f0e7e1c0c3748eaf125d0ab6003831d060a34040928117064639f41568a1d1cfa10642d98455082e33444294419914a243c72b8a0a882f12b42d98455082e06b44298e75090a146c3448a1a882f229c43083ff1d5e1c0c37342ad860a34040928a1d1ca238ec50a41bf860a0ab2003c1bf1ca20c142668007055a10642ef8559082e133a20cc8cd148624cc0d684511721105e2f38cfb095a105c0d688b510ce11441fd8abc882f308420b84191875133e38f87531c7222d4605891e800f39441828a6d119e29140d68007126a0ab666c81251b31001e1fd84ad0ab2177c14885bb055a001a266ca25144e22a45068e7d095a06b42d98dff0a4e275a0dfc1bf1ca2133c2f2855d0ab2310c46d88bb1b32116c2d983fb10da173c148872d0cf21c842668c06899f06fc24484cf08b6310c6c581ad1bca3e143a98d9910c5133e0df84891ca2310c69e871f1c721bec267844d149a22f40d6876d08360aba267c4891ca234f4182871f1c7236646528bd918c612b42678cc697b3122469e871f1c721cfc36b8ca507fa10840638bd9180e1c0c0d688bc97b334f44938c9f091a045c66d8fee837f39440df8c111cfa310c6cc8bd9090a31dc71b8a0b035a16d422a8c269887394c2cc8c429cfb15742ac88ae97b32f640d688af114a21842ef87ae97b3362c22a8a13121e177c5ec4c43824a310a608c305142a22c4519855d0bbe12b40d68e3b19b239f448d8275052216ec6fd8c070a3219f433b870f0c0e0fe41ff8a1f09060f446084e3b822e049471d8a1e9cfb336448d8edf180e0c3433e82fb0c8207c411341bf9356267c44289a9037e16cc0d6855d1cea146c4d38689065e309c4794e758b9637f66fe8fc4993f25044378927193e24ba737c5bf0a66176220ec1ad05224132156c4ad0bbe0fec30386ff0cee1db420e82ac9cbb1c0c38f4e57890a328a381c2910b761c0a726c1ad04fa089a60ec5bf183938ee2428fec9c6f12244884e31891231da716c0d508c610ba713c4ad0a8938960d48dfa98e7177c6394e198ce61c1a702c489090a2862700c489090a27526fdcc071fa23f126f2c5e10bbe23126f1c1ad1bc341247e24ddb8bc2177c52c4d71838a140264fceaf0dd2319a621c3051ae2327c17e82f9003609ac6214c05980a0f826ecc1ad2001375628e8f6289bb3f4426e4dd3822e3aba6e7c1251f7937361b983b69b7f139c02781b298cf177c6334dbd8b66) (ReplayFast.packedGroup 6 0xe3c2164f678ae230626b2c1691ac93d862e185710a1d3ba60e28ee8991b223c4e681f312952ede7b08c8d176d3d867b081dd03b2348a7b0cd1703c635225b5c05300aa01645b54f5f83ca075c5e54f4f9a2e07745db4a1d943a0c9c400901c9e9b306477c8e449e9706a443d4e3f9c520fec71f4d95897e36527a2c5671e291c5e03d87169b4f369c27a8d4a859716741654f4184da085a79dc5b9038a3b22345cdf3061e1a2a6c8cf3b1a5236440eb8d569e773cec0f281db1a7d3cee68d81df1a213cce72585fa9e53385400a8e0e9e4b06a40d288688087010c66f4f239fe202a2790c1dd18813c7e05d80de9e1b02ec08d4f0b8332083a775ce5f19d93b160cc8e329cab00bc03442e385320b8a614c07300e230a251dc029004e28ea711cd4f056e369a134c4b70a6213a20c9c19304d20732660c3dd0905160613881d2896b33042c084b4998333042e6460f891a3d2a211c4230c1e04e26fec743180d2cb60e581b2957b12fc2874a1d82fe0c941aa48518d023a52411c1ab1d2920561838ec48f8b018c50e8abc8f2311ac670478989fa13cc6dc478782ba01e4054403d87da016403a81531d6a1884043400b86ba00f40054755806202e4058811b1bfa01a23a6c1590876317236cc3f320410dbe1b78e231ee212fc1db460787da0d841d342138172052c08d419b8426083c0cd854e8a0f0d6c1dc841b0701141625c8550862f141c18b82be894b15a42be44479e1a1a72222c5690aa1100e2318e108803071428243a39d2e1b643aa43498b660d2218bc43f0c0d05ce25f847280af04942d282f880a316f43ef80511e1601442ce881508961dbc402405180a2015c1678b7481b7167c2ce81251e460c143e2405780a2015c2de881480af16f402885c51dd6170c428859d05b61e443ef848d1046122c05280a300c2017c02e80db199a353c15b80571e460ce206dc05f00ba11040e28cb280a33bac3dd80510fbe036c2468efa81b7036c2e285af0b9e1cdc351872d0cf2172477587870522301c7ee819f018e0b6c02f805d00b604340b8834304ea1bca0adc30f1ddd036e2d78eeb01b6056c1488fdd018e0ac40b885c900ba016c59640db81b6056e00185c50f01036e02885af0b9e1cdc35183410006122c2ce830f1e461e6202bc06100ba33242208da680a317142e187df0b5e173c39a86f91e3e3bec39586db0d061cb433c80030b92017402d87810fce1d341488c071fba031c02b80db02b60144208905f08ca05c4087415b8e6a1be40ba84a481b705cc06d83171caa056a02bc0b70806111a028c0390006018402f805b00a2033431a863b0c3601a41d184451786100402b43a3874a0e8c3c44f1f9dd61eea78ec1251e230c1417c4f0f87a2153a786c68d1ddd3c2e22a8efa9e0b20ec0034efb80061f52777c29305c53bae2c98e089dd30a6415d4ee3887a3452770c05f00ba168c2cd82cc9dab178c767c2930c0d3b3633c85e305262d743034ec985320c3c15d4ec185a6409275fc5691e713ae6145857c9d630c0c7994a3584ea067c0eb8ff2906712dc030805f14691d1e3a384ea900b0064402844d10650c6e0aa831a9d4f02441f54e278ab2389a750c5591f7d0a6e0b7829a81670c0c0594779815a1de2749c5df1ffd182602a86089cab052c72a409d80aa0272748c14d18b930060388c00966f2cdc74b4e8f8b7a17dc13988109cff0e846da44cda02615b4344852f099939d63c785cc9cbb0d3c72bc2671e35392e19583290151350e1808d429c770124026813e9c6f154438e85169c3301dc03e83ea9c0f01e403e8482871b12ec1c684e69bfb192430b4de58b8e144a150c2a11c95376e0b0813e9ba7091c1248287042d36fe2b585509b7b07cc113470983e6309c38485448e0706943814d9d82e2367267bc48519ed367e1c68407086536661c78c829b2b159c2a84d739d2a086c7724d199afa3fec68c4d6582de0be269ec8850912222a67fc0a10519336e091848299b30984133855099ab12e45eb85671f221542665c261041d331e0f982e0982312e42748c111987013c2734cbf8a5e3f8a652cd8908b61174651c52313f1327e053828c842b063410a418f8b46063c6df4c8583e6065a633c0251e4130ee61d895508ba258a61dc45b1875318e0e28a2298bb02dc06f4c1f84de073a50fc44118011c0e6bb8f691d291b0625c8f390aaa063460f447f8e061b0450f4121824211fa51ec5c717ea169a2b1c5410ac51bce51e8bad0de63442112c1a504fa0892621c1a503d530ee22f894e984f069474a4c2187f6156c7a64c1f8aaa15ac1074c118972155475b84e897eb0a7c5fa4b499146233c22c88b0947b2d2451e4bf5854200aa5eccd95180607746af4b5384e2073a5a4c1e303ae2ef255ecd9103ba355a0bdc147028a05ec7254a5381ce043a165c5a50595290e6b2845d08b6265a51ecd3f0de62f6a51dc2a706d5030606082d0946b14c42df8512943b24a469f81e117b5284e0a180fd02892776149829111cd27261878ede9253077c0f48bbc86433a7c6f4431f863e0c82422cb5313ba115c5094843990a0aa2420c0030eb5151e0f88546907f0494241454787a2151a3d7c1ad11b11db626786888ea73864115411f860a0ccc08f82f88e7f332c2ea8cd48e2b0cc42b785f88e070ff451e46e9866233fc17b453d947e))) (q (q (ReplayFast.packedGroup 6 0x1843b683b4964b16a416d8afe957b00a400a8fb29573145455b471b879616a42d682190e362ae4024846516151c6e31f86210e352ae628a8aa4909f29ec1e48ab89093042c57f404980920db241ec5bf0fd3159c55e400980120e9a3e7c7cf1a52355c0ec8bf68f9f1f3c0f081db17591f3e68881e717791f1e1e681931b291f16710816705ed1ece3d987c51656077c59347c583c207a461a47b398aa3c8459d47718216007a0f2c867035a24c200fcbb703ca007c3b88bb703ca007c5d541e5976e07940f381db17751dc60ef8ba6823302ec311861f0c4a19d432386590d923b1c08c464d9f5615a47c98dad183107de007802103ed005e00b852d0ee2193428c81cd0fd11dc62918016839b12dc2b685c3039a143234bc07b0ab215743bb8d950ee1193600b8529002e14b43f2455787f61144210451380ee01e409f43479bf2390c6f9431183f220ac242881c83f30e3c70c41f783662f5a0e6c3b11905005e00b80231c2904762448e1906f238f207dc07700f203ec0a140e3839a143a050c07d00f6155a00bc64d002d007e0f081e903ce343a00bc513002e007c3dc8fb5000d007e00b8fb5003e144c42c81e703d21a5a00bc51310b2007c0f080530142027c00b807d00ee01b403d80790f9e038c7918795023a1ee47db8339061e34e46718c391aba32d46ad81f903ee02ac017815301760fb47fa411d8a32007c0718311002e027c0508f2300f601e4710834702390c4600b809f01423c8c14682db0f89038e3e7851310b2007c0f481e100a6028403e807700da01ec010807901c631d43dc87c7051a1df40f98d351b0636046228d7f039e0f0c1f6836101560c4c18884ef1cf1038e2898859003e07a40f080e30f721ecc3e3c077001e01ec0108fb31c151ece050807b051a1df40f98d35058635f234bc77d0cdf156c6de866f1c723a52289c07b1dda212428f8d9510a900f60558eb2803f00f428c8c2d003d0c6e03d8079053a388215cc5791ab1007e00f88550a4a1fba00fc01f007a14642b682b8807b007c28c803d063600847528512863700f418d851181423eec146431b9f76193408ec07700f61e5442a82db0b72071408e8291182e0c0c18682470576067c6fe411d8142027c19c802103aa1e543e787b910aa0c3c6d3403d858a00f418d839b023a01dc03d8510823b003c01081b3023a1dc4292875c8637007c05080210a320734289411d80ee01ec594811d164a086c595411d843a087c5d5403d803e3bb403e807700f601e428c8fbb023a19343ca88590f9e1f1c18d8fb70f721ecc1878b8117a62cbc5ff8bdd16ce07dc0f980af00790c6e77680a10d2e0c6a3e3c7cf0f2a028403d802100f221540ea87c71de61ee23e3c7b3061e13d45df47b380f601e45ea901b17091a5e3188c928c9b01dc03c8519184a414c0848103027d047628c811d1f761f3c3ca85ab0a320cec34b87b9061e193234bc017013e0284791807b00f20bfc60b82db0b4a167c0218d908c9b0cec00b809f01423c8c28c864d10aa0b6c6d3464d802e027c0508f230a2712dc2e185128a230c0c122439b8142027c7dd8338868f167c1a3431b8a2201ec03c82ff073631ea00fc01f058b003c707411d984a042c82940e380f601e408e401f80f601e400f80e3023b0cbc63a40e3803e1934071811d203213c427a82b1014201dc007807b004201e428c9053039e06e45d38bb916f62c9c5e68185043e0b145df831b0d2e07ea162c2c50bea2d7c7de8bc8823b0284007807b004201e428c883d10aa1ecc82a87c7039e06e40d48e9516f22ea45d3867905be077c76e401f8c9a038c050802103aa01f403d801f023a2f147be8bcd09e23c0c427401f803e047627a883d09ea14ac3f4401f803e027c050802103aa04740748b5e823b028401081d500fa2f141f68077164e01e45bd807b1772016404f806d0176054c7de8bc90bea2efc12b82df0936119c08e86430c5e02bc2bc8bba9f7b01e45bd815300fa2f141b083ed088211ac24b86ed9f7a1bb280bc07d00f615527becbb90a822f325e7c07b00f22f3a326c64d0d11305e03d807906060bea5e7c30105f5193628c8c170c9a414c42c807d00f62f445f8856d0a822fe2326c5190ada0284010864d0a212ca65948ba904422f3a60bc5c3097e3df2071c519202e038c2e1856d182d406e16f8bfc982f01ec5ea807d181e305c2868541097e2162071c5190b7e176416b80a1004207345e1800f01c5406628f8848a02f02840078021039e038c5e150018052009c1534fff86123f227fdc38f0e8d38962ac8e249917322c7504ff38bd23dc62948f709fe30e241ec83ea9ddb01ec03e8eec835f12f40d78f3e9f8b16ac7e24fef8e0241a42c684da959b15ec5664fed8b5216b44e94fe5a082185a7f1c5b51d06301a7edc1a9034a23227e2c23b03693f0e2c682a89da73b4c3034f838aba3e0a7dfc6210ea1055e0ab8c5c9b7f16546df4c738ab231ca5abcb5714590db62d585ad06d93ef636283d28a0f00ec2834f9b852607cc1734d718b7235c27c9c5691f253e5629a8f939e9a15f27c8c581079a15f274fce9f188539760b1815d1765350e19188111c8a0c0472e8d429f1b178c7064f8b8b5a382a1bac37508ee0f827c4c30d05c13e0e0d684b4840b08147104f7d8ae214327bbc5330ed93dc60d484b49ed7) (ReplayFast.packedGroup 6 0x213e184884e880316ec1d08400953b12ac6b84a9b8956147427f4a978a4a07146b7465d860e1972549c49903cd2a2e124824306063d02287c0731d190b0e2e085330d1215b482982c30a1d0b7e69b82df1a952a2613781d4869f0d3c2fd4a8786460d3c67c4a838b720aea53ec65f03d929ee0d48a768e43178c14c872094ef1c942f587050d0229da53cc55d035a1c0433c8a779f861362286c50d0b42330252ac4550271164625585b70b21210e14988428a17142c2c0451b8a3616c4742434f86a20d3c72b85f886e70fc41b9421d80fe087468c4a1f84de3bfa4bdc025005230fc1cb484f85a63e923a4c56908850e9e3a485fa812f1ac430b83a7012e01a224ac3ef093a1252249c3ef1f01011e0258047028907ee0c4849303f5135e38f858709ad1f161838e608f7f170c2de85368f0b0f74781476d88b63cc201bc037015a3c2408d475385ea030a394c025002206da38dc75309b11b260b78688848f0824181824682e7159c0b9456b8ad602a21c8c39108651ade0b4849a85430a74150465d85160d3a316c1811029182610485548ac700ac263820d0a1b0f742aa44c394aa35d4513446d811a0e441f543bf9c123aa2166c0b505990eb618483528753059c6ed437386ba3dfa1b6c2db0baa043a17fc195039d0b36129862c853f12e4275423786ce08da11dc1511f2d08d61f98a1e8463408c11a82fe83cf17dc2cd854e83b70a7c64a84c281ff099c05440fb816201a2079c199042d03860b580e8807b0dcc70a402d9aee3da4676400b807a002c0168a7d01e6042407040f3807a2a1c016c00b005a04140858fed158900b60058ac31fda041c57e400b807a0a2c00582b1005a08b40b885ed028e0a2c00582b1007a079a005c515001600f4070cfed151d002e00585950b2617b42bd85791e52143401f836c801700f40058a8301c23fb457440e182162b82005c00b01c20174145803d005a039c23640e1801603d40798fed15f9002e10c81db0016038407d810b15623c64080810b155103ee0858a9e81c3002c0ed828b04323fb42c98599010a08ec07f82cc801703ec0ed803d0b2616641458219005a29ec5458a77059a053478c8a7902062a3c21e80e10c8a1ae42bd857900160eb454b40fb83b600f42c985990bda16a4145821904620b6c16883a914f629dc78c8a7901f6040c54780610b2a164c2bd85791df22a542878a97152613cc21d849d14810ea62c985950af615e42878e0f002a0eda11dcaa5156e3c645564231807a164c2cc828b04320b340168a9f15623c64554822d8082383a0edc57b03b5079e01f802c83b708ec01e81e7007e076c54a41e7807e2a02071c0b70c1101262bd8af4807b02440718049043200f42bd81e7154d05767f68b188093038c0ae8231045a0ea42bc85950af62a9c2d58faf0b260a1c1df87230a1a3e8402443bf8b2605842fc43a9843200f2118c15d04322a7405580e31d6505762b1823b04622b2c1168595050e09d45668579077e002c2a88adf04b2057456a83f50751057611d8231159601dc2cc85ed0b2e05722b1c23b04622b2c03b822d0b2a16642f68597050e09d404a8097159a15e4005855115be0fa41d4815d80c21c8c1f28f1b0f0a05743e28ad708fa2b6c568897b15750ea6569857915be2b7456a835b075213c476586b6845b0a1c145822d016202ac5608ea9153508b61df857b0af216542c9822d09de14342d58e151db200a400a81b915a6158c11883ea8ac72b7c2f68247159609641f28ad706ba158a116c57b001615e42d585a9050e08b47d081cf15ba2b7c01483b715aa13c438d422d877e15ec0058579050e0a2c3648ea9045a2af41db8049161a2c9458d8aed15ea2c4c158835b07ea1ca427e865c809316ac2d480490e37281c29489fe8d932b740f08ac888db16ac2f6884d1da201dc7d843bf8af6002c10c83e908da08b47598a9c81c715ec00540858b521efa024c04909e613d458a404995de13c4573402d8b520b6c543400b8516002c01680490b2a164c2cc85ed0af214340428b0d160e0efc1e18b0b1512042c01f80f506da0b32042c02d1cd216a42d6846501c60212236c5ab0bda16b41238abd18d10db67d18fa1048d038e2d485ad13a62c441e18a8e810b2a5458983c1163101262d482db164a2bec57c83c31cd22a1a016c00b0b2a164c2d48287051615e401682db15f20db41d9801301c500b60168f290016021411d804915a6079c54440859e52002c04283b115110216158800b07623b645508b09010a00b41e58287002e1c8c0058f0702ce2ae438d83b10d922afa042c02d050e15e40058219010a0ec45874085805e02ac02980170e4605241f8808504be0ec4580402d9e52002c2ca85ed050e0a2c10c8b0d152a2c941b680490af2014c1f18013001e00b40278aa716362c5c2a78723048e02ac1f8821702920214196825f1609002e14582190eda018c02983c707922c6459282b115fe03dc0818109109e2abc56380b708da3c6470d8aa7046208ec57a8add07ca01cc0c2800b162d2bfe3b683c915fd1db62ca85930b3217b4145876d152a2c942bc8e73007e3ca4286824716263e8c1dc8b19021603d4166476d8b520a2c1dd876d05b62bec7948a868edb0f141dd85950b2616642f6876d15162c442bc810b1ce600fc07a850d059a3e8c123476d802e)) (q (ReplayFast.packedGroup 6 0x3702030cb7500c2003402e805b0fbe3bec402846514aa1f44396848907f61b4421080c70302043a030cefb001a000c0308ec10f0101863ef8a550e5a19e400184551f9e2e44063819f03523fec3f1405f860a209a00dc30b048100662ef8e0c801b006400682d700062dd403081a90fc6028c297800d00320b5c5ba800300c2028c28c87bb00be016c3f385b105060b0400d860d03c6075c5df401b8032000c0068283053a0b042cf82d716ea1f9c37e87330e1a16c403080a30a3206943ad819f014a017402d801b203a3cb42af857715162dc410b84af0482140409b81d703b23f2c5be81fb16c50a0e006805f00ba0a0c18685c505a10a0e00c800d05ae2dd400187bb0fce1bf439b86a30e661c34396868d0b620184051851903521f8c2d5805f00ba016c3068341050609ec0f18a3503ae2d7c5df814d058e0a3c2d383f900061e343cc829305c20ddc0f884450fd50a3e1588003095214041fa840d0f1a3bbc3cc40a3800606a43f1819f0f76017c02e805b15b613a464985a30b361f9c16885230b6232ea030c019001a0b5c5ba8003051e028c001806100be171c6f2902d097e1f8c5b885291fe62e52147c019001a0b5c5ba800300c2017c28c828f0b8e14bc3f18ff3172a1fac2b38b66851f000c5ba80a38fce1bf439686791d2a1e343cc400d80061eec052800d00361e04051884103660a340d2827d0565028e00c800301461fb43c0828f056e0d140d487e31ea6040c0848f64868b000c3c080a30fda0a3c3ea85bb0522301c33b9033184a19343f3846316e21f442ef84af18ad0ade00187810522003400d819f0372301c41986770fce1a0c2dc81c505760c346d68810851f000c006801b0faa409c00c85d500060a3a159c05f00ba32b476f82b71a1d0a3e030805f00ba14d429987e30fce06a40e28d131dc632aa089c55b1d25024e049806881472bd400cc0191096031c0518b750006029402f805d00b6006c08987d1022a112c2c184870fb21f542d983491fba1e641478291060a04943c08a1305fa0d140488cc10421044e00c80d51095006602e805f05660b24186811302e21eec0518b7500061f5400c87b08567044c0b880a316ea000c3dd8781003237e439b86a317220d0c0cf82751675044e0b8811306f2028c5ba800305661e04494834d089637e43ef87d5192e1cd420286f90c1e1f62159c11306f2017c02e8345192d044e3dd80a316ea000c02f805d02260b2418682b302e21f543ef878f14a90ace5ba805d00b6212c08a82b301aa1f42159c44b018e000c3ea83fb0845044e02e805b05660454001878102e2017402d81131253031c0518b750b6a1eec02f805b05222a444948b388567000c15987e301462dd43c085b50896173c39a86f9166605c407e8b790fbe1f543078f430fb12de605184649667028c5ba80030f0216d422585cf0e5a19e4643884a8567000c3c080a316ea0acc22585b50b9e1cb433dc679086f0a440d482a88567000c3c087bb00ba016c159830d0226045406381710cf50ace00187d501462dd4030805f00ba2ccc5bc8ccd1966333c1598437000a1a243f34b799666018402f8e23056e10f46a94b3380ba2ccc664843d1b51028e3dd80a300ba017c1a28ee118fa000c164830d0b521e643818e0b0eb52d9e25f85169667018402f805d16652cee02f805b0de5028e2de85a901460b3c2458e53074d2cce7118cd2965f078c5e34a8786020c8c6b08a8696572cac537852b140d2cae292851f14050d3602d834c84db153c2aa826d1e152ca668d85d51a411d3e1c7874e9637147c6f447438b8a2c6a15fc743057d2c9e25e818b09d118461878ee90c221bf258dc007065e3cb218ec31d116a114445445518a82363222ec45d1691086e10d8c30898f01bc03a8c2a881b01c467842f786060bda205cdf7086508d60388234870b106c01d838484ab1034205802a83fb062412a81fc840f131c1038550848b0c0c1048244818b10340624b17898a131c5744b159f8e172a22ec45d08b6226a3c4cdc50f12355a587ce1d15752c2610485048e37157413e81a70e35032e06588d50ab629c2582c1a920ce147c6584b019ed6168479f4447822e111a3a2c45307fe12343a24aff8ad217da57dc56918312ad60ad8fa91e751bf62d885230b99111e2238340891f0c3c14c8df9156a3e9c396873702a202dc748868d0d4619d46f982e3067e195c039824d1d0202d437e848f02f12be603b824295eb172416d4aef852606a45644aed94421564512425b9666270a12bc25b04ae34da574c0cf01ae00aa55ec14b15791d560a5875495cf122463541cd8a5e073256fc55b1b792b6e0f18f5e899f133c3444ac3814e2b0a56bc3ed1f312ade2ca8ab6907b14cc41e4ad1897e3d82566c0ab1ca918ae145862a8db310e436c4acb80de30a2095c16502552b262ac8de089a7178426940058b620012563c55b1bc52b162ac8dfa8d43157435044cfa066133a561c3291b652b061808d00957f0d9c1b884328d6f11ec35b469b80961a6a55ec0ad02f12aee0a98f1e95730c141858cca90730a4c41c43458b3a0d1255bc59b0b463732558c0d901a208f20e9c26f03a510062928400955f0e3c65c44798b4a167467c84790e752ab62dc8ee895530b646a14aa58a660b647fb4aa19d3a04e254fc5bf1682349464982710c61) (ReplayFast.packedGroup 6 0x227450084890ab6128a2c3c56907ba1e1483b819b0b36158e1358f2c8a2f3b6428b428780060c247d585ef0b260a1a270c4891fd1003600180910019128619f81f104ea402a1c8c2d920a50186001839112ae1e747bb89590a3e000c4ab83910f3a3ddc4ac84ab1c9e253c4aa84890942157403044a182521c9438281a909b10e464ab895d129e255461d84890846128443841fb83f63fe41c844d7835212ac1488c4f167d0e460fd8391129e0e564ec80030fa63ddc4ed85a91c16135c44a439183f616a40948e0b09c2158c1c8889913da15741ca4577852604a44fc857713c50e461c8800305260ff4094875d1eee227c44b8577a0ce1a042c845638b7a04a44f78999113a121c0d287031c2e0c342ad8f2d1401138600181290f3a255c4a988711eee121c2ae89590e3e1bec21244d7a0ce3f442124391835a1574243839089ab0c9c427445d8aba3dc2228c4511c3d07ee0fd894f05d727644ef8423112a1f4c14981ad1f06146c28c84cf13b507ee21181fb13de27d444c89ed0aba06b4700845b1b1507ee0fd84230252121c175845d1fd6134e54689f685d71384175855d1146226c26b889689a313542688b4e85d7121c09482eb1fd2228a175c48709a60baa270ca0313ee279426bc4870272123471744a38fca04a463287f105e627fa228c0031f5615a42c985951e5a17dc222816f1ee5108e7058593001640d4805818d081a107e10b8f4104d617e2206c0030616382c0058fd52016164c2b48f2d04063a2c2fb43df86160244753814507a233721d1c55d0ab2228215bc4bf1c6d07ee4ae895703f621c42ae8953090e0adc36741fb92a6121c1fe895509a615644ad8e0b0616024400581fb16c10e560d68e011c2d0e460948e16869b0c3c38143499db238da1a2c4a50006171480e8ef90bed0bce28c84ce856f11444a842b387f62c72147cdd71ba211ac67341e78006330479a83dd05ea3bdc2a941d9841232443044057860a015c41f412983ce076409485a91e09079e0ec81290b7a16a40f382838ad20a0a094c1290bbe0a3c5048845068a079c24585df051e28240ec82b7018e0bcc159434583ce2fb40ec42f382e240ba177c56920ed0aae25f857120ed0a3e09489d3025211940ec856914ea079c147859b05070a0c796428f8ad241dc0f3412983ce10147e081d905560bbc1478003198204a42b1428f83ce101414784b285df079c147840507210bae367889a858f12e422242ab851e079c7a4846303b2177c50489e913f6295416380db1f821014155874e858f177c5008a0903ce0a3c7a4844b0b5a07642f385e510761b3c45042ab80061cb4380872f08660de42d681d90bce177c2f2851909ae28046cf839509c20a8c2d3428f83ce10140ec80c7051e16f423185d7085a0de416385190bce177c2c585e5055619f471c870509ae14d450042c7800616f42028fc10b5a2c5c1ee85a7058e120a167c0030cc90ade2f385df0bca2aac504428f9cc2000c0f38fc1018e0a3c58b840503b20adc24182ef0aa90ade00181d903ce3f04063828f162e0ada163c2f31e590ade1ef8ae9041a1112147c5e70bbe179450489fb13d21154555428387ba154c17585ee83cf17842ef89f313da0a0c4ca85e7056e1a7c37b82c703ce0c3419e84a31c05079e2f0828f13da076464d89d503ce3914232880d1605079e00185e103b2177c4f98c9b13aa0a3c4f685e70afe0cc419982cf13ea116c6cd848b1ce2079a167ce5103b10ade00182b70a32178414787dd03b2162c2bf872f0d0e17344fa8e451eee0c3419789f11c8e2412163c5e10bbe27cc1478283132a076419f830d1e5a380c2cf859b05823c4215bc5e10bbe27cc14789ed050626542f3857f0bca1294326827513ea278422a8d0d1b361a8c2458be3067d0a3e2f085df0ad227ca141c5e10506177c4f9828f03b20adc2cf859b0be21cec160c6b70a9d0ade2f082830bbe27cc79781d88507076419182b70ad20a0c79642b780060adc1478499091607641918bcf0602179c2ef857f13f60b045048caf10262e32160c00303b20c8c5e78aa8856f000c0ec8323179e2aa40018519051e12640ec8323179e177c15b8a090512129215bc0030a320a3c24c848b03b20c8c5e7830105120d4c0b884a50567179c2ef89fb13d232bc550428f83b20c8c14781d91766049c00181d9064617f45e78800851f177c2f08e0313e50a1e7258f2c8507166c83b41fb8a3212920ecc5e303b225742c581fb0cf20aa40d285e30b5201842f741fb8bc625542f386f503f6112c6d085e303b225742ef8afb12b507ee38585e303f6253c4aa81d912ba16f42ef895b0b0e176c2eb82d70a32237c4a8844d050630647b3855f1ae22562141c6f50bce36820fdc5e10bc6254c20281d91c5a25720ecc1d90bc6177c4ad85e112a6179c2c4857f0bca104461d8d8b0b9e067c39686d1083e0de414f89570d9e21c4048900c83b3178c2f385e503b22aac4a8845512a907662f085e312a6253c2f380c71e9225444aa844b14aa1cd437c8da10bc2178c4a984050bbe3cd44ad4061860a0c2c438405d8ae2404202dc389085901460018091206a0a1c006cf650f0e0512001c00d00c20b64006806100ba016c3ef82cf091601440018e6510220c8c3e887d50f320e8c06381810219043e1ad8380814b067c5c840a389fa))))) (q (q (q (ReplayFast.packedGroup 6 0x12523b8c7711b210c467e08310940b178c70b431d863a2d22501c55d1c991e1e6b0878694031c047c184ad1d42218c42d83790b663b322a3c3a90a8e3a9a4ffc30f10fd27f66eb8ddf077a308a4fdcdcb18060ef46e44961922a122449848c99192122445546cf98da1b3a488c961090a258a260c911091213024fcce0514411b3e6688a2486630ccc19886ce87bf0de41ef49f7923221847cd88e093df178c2ef88ec920f241c22d8455121d278e0b6816b0bf527862da85b1126d276e74a8c0711d127664bc848d12dd049e0938999090216946b24999824e120a4bdc9bf091226924bbcbef16b121362d0884d0f61256649984891231242e48588690ab221b2485c55b0aba24e23a7ce7d1156156c51546638bc6177c4c543518cc61d3c1a846638cc62d2c1a8484f8b92274a331c6631b12329429681291216328c2448f850a46213a485c0c10a46242a3b7c44b0edd255e13a8e9a929b029c24d494387fe1b7a060c3510e9e0302494c5e30bbe21fa45fce3118ee121c45f489d8716139a422c5c516a912f625b8d2506ce33aa060c4bd002e0d44266889b0b8a16ac42284e3009e0e2c39e85a71212226c2e285190bf62274207802504c6030244ec0171097126405448459136005c484889b002e13342e285fb0a3221140b6889c897b0d4428c84e91096039400b8351099a146425e82630b46226c2e282d112130cdc054489f8bc6177c4a6489d802e02a244dc3350ade4072428c38f09cd213e502855b113d2136068843285931ec42734263839e2d4c13140e781ce0b220c7c5a3031d211627684e70b46166c25e884505a1212e00b85190e4b13b41c58724831f063c274484596a63e842be474f802e14641c6838f0e9e139c25e87e090830c1c7e44833890a122450d48278abe4072406c0170a320d162b48344836f00a400a81b68747178c1d143518cc614a20bec17d06a114a6294852d1019154e0cd8552902732bc4fd47cb8b5a10142d3469f8b5a11cc3dd4687866a02a2217c5a10fb210ba331c01705e51646243848912ed15de0b780a88a2f178c3e544d1865e017a062c12301890d3e193834e8747177c4c3434983e218aa0a1c09102850b06351840a80c3145c78a400580c2001473382c084630a740b6816904620b42160c061193600140308ca700c2001416084051c590b0640982c10cc604a441c85910746264c4ca834913350e8e40982c1000a1a7c1d1883900c2198c2c8830f08c6309428c84d10d0e15dc13e84851f191a7e2de85691e5a39dc60c46638252250c4aa88df10e2254c2ae81a704fa12142f58e0d0cc60c3458d868912b11a1e57788a08583204c03080051332255c44e82c104fa0c3c19f868b0d3e07c40f9868714023cec6ca89fe8aef278c1ff85768b232414481829320ce0ffc3408590874f126c1d344d195de27ca1a4c3ff09ad0b066538908850315a47968e030b3e166c16082f882ff15a42e184bf06923d12002c4d1000a280c030817f0aba3e2c451417f93fa3e2c0bf80d512ba0a4c0948e17090a27d4202858708660a045044005800a134664d8060800b018441388330aba3e2c1d188711136161c1498899112e20e422a83ff113e13440024839a0261b2424d48339ee2209e409889d12ae0a4c4fb89e51dd62952409cf8b00c1203629189fe900b07cc713434f8b8a0b4c1a748019e9210bc204817a87370c9c1cd87808fdb067c20547eb87ba373a3f3cc071f9e067c3f2c0c708151646094890b0b22240a205cf65166a40d21d4c30b1d590bae1d383a90bf50a264fc845513cd05fe0d688a280c30bac0308323179e05fc16c87de82ff018417583230d120c0429b828902fe20541a9840b1aca05a42cf8f2d1581102e19185790bf90a261918bcf05121cec2be42eb85d616a472980608007000c2054255800609523f1c003150d1a6e001869a8fc3000c57447df8006350a3ecc00315610d3e001834e8fab000c4bd423d800608f23e9c0031eed15ae001856a8fa3000c73840ff800603fa3ddc00314791ec60018a988f3b000c50e479980063cca266c00309991e3e0018f4c8f1b000c7ca471780061c5a3c3c0031ad51e060018e4a8ebb000c3c3475b8006395a18fc003063d1cf60018bf48e77000c400435780060d5a151c00305451c960018c3e8df7000c80746f780063b4237ac0031ee91b3e0018f868ce7000c426466580063c6a270c0031ded134e0018ef88513000c14440a9800602a2015c003005511ce0018df685d7018423289d305d50e562b484730412168c2cd8f031c421adc2fb42eb9ca6166408f808503f70cbc5d0805f093504e6428870680c304e4030839502723fe409c8f5500c20bac26981fb07461224332812909c1199600183a302521d7445088971eee12b41fd829316da227a0fdc1fb02723d542c344d380061f847bb89e307f615da175cf55025226644fb889d09120bac500855b0bd619cc13e81a515bd0bae2de85a90bde3cb4185830d052600b444e413980c204e417544a3800615a47d583dd0f0a161c5498203015104e60fd80610252108c2c384a3074604e44fe84e1114504e609489d309a612244f189fb02720fec2d984ad1071134e1d181290e3e1cf4397813909a612b433286cf112d199609483fb0b663b3a269c12916de27a209cc13913c5128e50189f709a6) (q (ReplayFast.packedGroup 6 0x25f22a3c3db0aa905560aa90028a2f14ac46a42b78ace0ada285c1930a161412279cbc307722f02278c4f109e613d46dd44f19a9e13c46ac44df9b2a141429b44bb8976412c5da81dd1a4112ee6a38b2f1a290d96026839686bf0ef46b743139a2230dc10f8d3682ab0c4c0ee8154862735f42a88d9285c32f1c6b383bd1ad90ab622583c70782365c0f18d2c84b714c47fb41e58cbe07ba09dc1f9071e2132052c5b318a5000e052800312660d4449285b308aa172c3968701027617a44ac848501aa24b47a38379071e24e426f819f00a24194436413b8006029449285b306a224cc22a85cb0e5a1b44395890d0276246458f83fb1c5224e41bc85ab1ca623b476a8b1509522d4209dc003014a24942d98351126611542e5872d0b923e2c436800711da145c09d8938828309c42fc4003814a37ac00140d790c21224433400383ca050405283510ba21cb433c80031696001c06b825b09120ab212dce9511c1035e0a080a503ca000c1a88b4b000e130423385d10e5a1a3433c80d70912069443340d790c223cc47089f703560a4c74b81f305c202e412d400386a202942e8872d0cf2000c18940cf83f23fec79f80cf01ae1ec2189c38f01aa001c7fd8f47033e06bc24282ad9d2a239a0d7ce9511c9000e0fc838f0e5a19e40d780030fc2031c25d8c891e7d07960528deb06ca05042f480a506a21744396872b000e07941568961143612b451e835e855b0c4c2a341e58bd2119c2428c9d03ca0ab2189c4110d1a19e4500886911d22e3c7cd882303e602e4772825b819a0c4c12d4547940223ea1b2c141014a0d446f5858306ca174439b86a30e5a19e42f480d50a8e102c2fd819f193a1dcc4ed45838ba21cb438887010bd22a2c4b045478b660354205892107bf067c25a43658ba21cb438887010bd22a2c47d414186ca050405285df06a2241c2e887f10e5a1cac3688b4b0ab602941b289070282218443183fb1c5216cc1bc80071906216c43584af1da905061b280a50bbe0d441ef81410ab229ea1efc365014a177c1a885d10e5a1cdc33c86c30d46156448588fb126224542a385830b1e031c3f682a886cb0d942e4813a8007000c3a34365814a177c1a8836507be24c42ac8cfb1d450f7e22f800486cb02942ef83510fe23e2c485414198c22452052c365028202942da83510b9a1cb433c872b0d0627fc66b889086cb001c052c5b506a202942e6872d0e6e19e435187e683633fec1c781af000706c400140a5828226d418581410b6a0d444e184550b96024405289a907f61db2052c45501aa0294028418386ca060c06383de8f3b00fc5de460d833e3f8a2fdc5cd0e5a1c4438084ad189a1e74647441593f238142438a4e8283050440583511fc6067c2258b01109d104e22f8457148105565f88bf90a822f420a0c80b105e16d40a083510b9a1cdc351872d0cf217241488fe31f9e1f9c0cf800717ae11940aa82db082a0ecc6da85fb0912104c1bb8cd7119517ee306895f12ce0e844a744159fc6067c2da85cd0e5a19e47e785df09d6105455b860d12be259c73f894e82ab202c0a083511fc6067c5eb85b50b9a1cac341872d0cf23f3c41787330e1a1b442ef85c910a6156c16d8155082a0de47148871117110562758daf0952105450541558c1a21ca09dc38f01aa3f2464b8f47096616742048d050276055407087a70bf5220e1ff8c4e905f0d4440585b50b9a1cb433c8fcf018e2a1c7f1460d8b6a173439686790e561a0c306480b828216d41a885cd0e6e1a8c39686790fce001c2da85cd0e561a0c39686791fc6202c306c30f0c19202e66b8f4a8c6b18d464c8a3e8c6b115c00243198e1a140a15ac5df1739055616d8c2e8283223452185b506a217242e5872d0cf20504232815513460ad466b888a856b26bc2da85cb132e1cac36d87330e1a17241858091056a270425b8ab3151a051405f880a82ab05042d583510b6a223452185df063205542ad86351c16221a31ac55b091216d42e5872b0db61ccc386872d0da20fec71483791c32151c44184cd056a223a2a3c30b105d0c6652183510b6a172c3968a8d0d1a19e44cf85df180e3f3c0cf803900a2001c51a8885128a3b94795855b063202e45b780cd090a096e7738634828322340a083510b6a290c2e5872d0e221c044d189af137e096c1fd84ad1d42323c3908379033e25242a38006828322345218a8d028120be048882e82830d442da85cb0e5a19e42ef8141134a05546038c5b033e01420a0c5b50b961cb438886790bbe15640a0815514392a360638ae4911b37b444680d5014a3fea446c3510b6a172c39686790e020d447c5888c93ff0d443068cd713fd2a2e256835f0f3a3a82306c5b5180e18340eb8d7a950f067c7fd4871895e071479d850310e20e8443a4a75801617ba446ca7519ae223253ac1a9191d28f624481e4946b25140f98884943b26946058884828315640a04a1b922a3e0c43042b587f616d415a4141828212b4645879d833e0de42a342b5895e0ddc1d08503056a0ba2196c2d30f3908c6196823087370c8c1cd405186160142294c529165518462d886108fab00843ea41d98606076244ec4bb1139131e03884c68967101c259482f89122d823b6c489105d1a4e2ef869282ab12243b6411982aa0462509c531153d087613a821c8fab004c3ea449582a2) (ReplayFast.packedGroup 6 0x105c43489e686a715ac4f2820d132614d41c842f9841a264c228820d13260d4c4f5828b05f2254420b89e706a20eb42dc830d11c90d4e1068b8913250be62b589e506a6146429a89eb05f2219c44b42f98ad627941a9853513d6146410689930c1a0be21a9c20d13260c8c3eb8353102a3ae472e873a86a715ac4f2820d13260c8c20b89e70fae225c0e28cd70cfa19841a982751886148c4f5878d1022193439d816915810d4e1808323094a15f41a98ac10ade1d72106c20d112e15ac5a589e4841b08344f4842f12a211b613e83da885f083410c8006841b15a42b589e50a0a07c420b89e70fae1e344f5820d12a20a4c37e86110e5a240c3468f89203908362b589e50fae1e344f58505082e279c584820d112e24b44348902882f1f5c266800487b70694337423f9756347c1e08d20847b0e840ef4207816e2d0a0f0cbeb1a9607846d541df840e085460a81df178508560f48b4c840f368c5f081e11a89076e5ec81db03d207846a041db97ba077c5df41cb9ce639a427540c58a662132030c1a51155014630480610116171c028408b907e000a028c0610b5a01442028e631f822a8c00180c501161eea062c0511f8201847318003080a2a8c2d1823d0fb20312028c4ef00a2168425481cb085e1f6421983790896105c0d484da83973f3418581ca80a3132c27780510116076c03d8faf0752072a0edcaa30b5a1eec050408b8712325a028c4070b4a01842d684cb09de00f41f0846d011611cc70c84291f5e01440e5c6971ee1022e2d680a103b6072c2ba8de480c3326c05084bf202e159c7a28d9520ee0f6c045871d00c216b45518832811712fc103830b01161a7a030c59d00c1083e52f81c5125d07560da8215138a06342d584e51f92394c2b481d5047e083c4a685fc938b271410ac007042927160c681b51f922ae425249c193820eec1e48b9a8d5f246c244893483ab1e1c1ee8ea703a904ee09d8f3e8c7b14241da43f38a6a0012004c63d0d5e11041f98009017906466d2819082c305840b1881090eb0c3c43a49c39c8a287c60c49c19a0e0f0c5cc4819855a20641dc8bde936f15e43c748199032347a4d0c1d30b02391232dc0ab0cb5265e74182ae92bf353c1f98d549273307c5a98e448a8b0f7460841d589720a7c1ee81d4884f109c2a249338b5617142b48f2d058e17dc79c8337065e11de762847709351fa629787e8897b171c641852f17ae12f40278b2c925b171479682c7065e38ca485c4b920ed241e55b83b309cd222e0e78da505fd0e2e1c583930e791fae519848914d91fa62e38d950e3a1fa2192c9a7091227020bec309064a05f22c1c1ad0b050eae1be83aa8b0714742c146d5935612244e243ab874216dc7148e3f0daa122c38683ab0bed19461fd85b70ca1137e76c83b107d5039614e832f1d61031607280c4882726dc3f543ab8abe2a6a18fc9a90912270a15bc2b71e890a262098288848b1664705408b8116222a0dcc5691e5a15dc2fb40e7866e039a069c07b15f1028641f800309be02440508245001620ea050c4df061620fc00185c90996001429380a1164a17ba050c091061615d42bd8537040e028481a831f075606e4069817a8fe3002c705456381220c2c75e903489bf132c2e4883f0006137c18289071ca5137e2c387f10ad21efc2b184de920f0a042cc8330894716742d084a28fd7268424289a2859f16b420287eb07ba2a8c6608f3502460b3c83b85f104d91e1e1828be90f0d1ba637480a8907f06041cd830906a62c8c2bc85f88f0f0f7441f462b920e2c42262c0291661128e2b18444848f1574285420986f2136a047c3030412091c04784c500ee0a8c198878683cf3eac2b484a320ee16842cd81e71e591826293856b899600121a4c19f06910c7e1ee85ef0b2e165423e848320ee05a42b542f9860e3ed431582010bde0c7c2cc88150eba0be20ecc3dd0c1207642d081e681670a747588c3d01652236197888c906712fc3dd41939b2a064c419458b89523c3a2bfcb450afe162c54845478a3e2a72006c30b00191316262854680b7101c02d476f8ede274a3a2c5e10e8921161938844806f052c01b43bf9f8a0efa483c3bd161523967d68aac856f3b6415b43ad83020eb203ec07900fa1202409cb87102522461fd8ed4911b15a480e41f583ea20645d8488b802203640bd487186020c8c140486999ae397c37e474b895e1d2a433c1a51fc5214e28c8f3706a106566d28194909b15b42678cff0af91a1e19b8686903307d440c8bc2906715a42e18061897e0182349c1f31f3e3f8434941998332107a15ec5b505320af2285c1a7172507460e8850b164d20be226891a904715a4781854f0b36158a405c3a1152d1fc62528c9f1ef23f9a02ec05d15a1158e0dd856306d5160e1d085828ae7285451883a113bd0dae2b4836b1e59155660c8e771c8907562aa854f0ae63e3a0a0c1d5151205023f6c30f11011f9e2f185df131d06ee23481bb0bf1048624c812086d73bfc2fb434b86d60d2a3f0c00f0f4f008c1cb8e188cbf39dc2fb45018956140202ec5710b86017450f85f882b7056c32f8df28a1b07c4286476d85320c3c7d34747891225fa378c94909122512243c83314a2121c511465f83e2045c28645fb93f617ec5fd83c31b8d17ee1e483bb17f9160e25584ff0de213622a8c5e10bc6))) (q (q (ReplayFast.packedGroup 6 0x17c2c381448287011c2f481bd035a088c24380c90b52048c1498e95108619f41bc8641044e2b1c0a142278bde403403f81370a1a1a82091c0470432121c0c581228447011c53c869d0432088c113800703160cbc2b88e450985089e41f80470de23ff46bb42238bd2011c0d68e950cfa1c1426c84a90c820a4c563883f04460aac6ca841303e2280a111c2c30fd506f641f8047043225ec20a81bd03160aac02f814588da05120e4c4271dc900be41f804704320694017841303161bc474a86810e6e290c2e8402f834a17a413e82230b9a1bf42c28ced0cfa19843208c4303de089c11581c9005e196a111c27d034a17a439687370cda19e41be822a80c3011c10c81a91fb6122403041bd94c6122451441b3808e08640c5815a828b29942448a2a828729a42448a2e8247259c244898081af011c10c800712d212244c1408791c212244734047907e011a02fc74712c9015e0a281f116c9011e04380d700ae0c2c023805f0912048c26186d50366246c169896b0f0e04943b98143146506ce043812301ae1b5417380468247021c06b804700ae0c2c09185e90969017e04380d7008e017c05086d50d5e06cc35786d50986011c02b830b0f0e04943b98a6d0287050c0638ac502e23f3c0cf8679206a1a745ad405f810e035c023805700be06f453684c309a22bbc0ad41bd944e130c023809100ae179c3c3900d02b60de40de86ff055629140648293056506f626183dd0bd22bac7a280c880bf021c06b8423008e015c14e831b00be080408f80a88247067c53a903480bf17a41ef83a8808f2d2c02b897b063a011c02f81bd024625fa0decb4b09a21052091cb4b12ee0a4c2e88fdf169e088c39b405f808e2d2c18e897b082a000c4b0878705a625fa023cb4b063a25ec20a8489008e000c4b0878705a62592023c48916960c744bd841500ae011c81a8275024617440de8737061a1a8c02f840b12ca031c7ef412392ee0c72023cb4b008e1fc42b14047969610541858047024a108a02bc1231696015c18eca2d0912299a02bc1230daa015c173c31d0845045e74b86771d0e0a4c18583a9206a07c413a82e7166e045c0b88142863b130c18581250ee6017c0a180c7061a05c41a0869d054b19e465b40578246130c36a801706161abc18e81250ee6050c06381711f9e19e434e834106860c3413a8f1d00ae40d42d285990b3e0a941ec869a863b048c35786d503670b4c0adc96b09122612091c0c102462d2c050841482470d443c3842281af021c45f818b0366056c46480d710a60d441ee86c081af021c0d98d3d117e062c223831d0ba21cb434680d7010e22fc0c581b302b623242238293063a2d3c0cf8bd70246161c44d84a106ee0fe470382c9824202a20adcff30365035e06b815b000506ce4588489119d062e3c3800682eb23cc24488f8810f16a404385ee818b164448840878bd20c2c22880870a6614d40918b051191021e1858087119211442f48b05018a048e46584891159021e239830b117e34f4182854508d2021c0cf84ed17ae2c841c987d516a61684703872502460f8c12a4087861622fc2a284a10abe11442f48e950cfa1c3c0438b210b4212a470385430e4a0f4466d408788a20c2c6338e950cf21a7433e870f117e1514250889d0abe119c2f485791ce605d43b485050a860f4425281b30592062c1f48e150f66077c56b86cd0c4e021c05780ad068514163b484af099a232a0bace730af23a5433c869d0cfa1c3c45f85450942157c23385e909121d840ba8543095e1334456417598ce22741e884a503660b240c583e90f6638540ef8ad70d9a189c04380af02ea0d0a252c08d07260faa250c8cd091222ba239c30b08e6232429a857d19fe1e32239c30b09961f8422888bf060a161c3e98473136e15f2239c2930bd214640d48b051592235a228c3050616111e439848910f10df667682af052e0d5e3518d771d56053c1e7848901350bc6227905884ab120c0cec19d04a905f600189d112820c3c4c740c982fa2634064811f060a21541ab85930dd103260be80c913190a062d1828105e211121abc17d1ca626321a4c29105750b4e18781808447067c35187e48037178c2f58695140a067c7068ee504ea07c400d41818302031c74b86770cf23a1c34e84a11dc90606048830b1eca05140b8844682fb05f416e842282fb060453787af1d2a19f4320870511b2157416e817d139e11b45018a7303e215a422284a90b36136479685f70a3220340b78f7b0949060646c829302fa273c2368ced14e619dc2b482c71d0e07c47728df3061a407449f417d82fa2634191862d030105f67ff818108a229bc53982d314620d5c389817d127e0a645378181140e0df429b8eb90abe088c1a48e2686af38e40be8437127d0b4e3e28181830221541848b231c6a3cb4222826b037106060c088d914e605f449f855b0bbe1c7c71c8fff181629ba0c0ca6b0912398c518417d83020b4c184885502fa0d5a1f9c3f31849110e0da8add085f06a40d288d486e71b341b9441787260a7c6c242bf8522071415f8cd684e312dc29885bf19d618c41388e1516810c9e0e282f999ae09f474f420d841a264c17c89030886157c19385c5082e279c3a489e9095e10bc32e87e3112e0d4c4a8442f841a264c17c82d312050d4e2ad870885f30d4c4f582f9112e) (ReplayFast.packedGroup 6 0xf1c7f28032823b00f4637804d1aa604646a6841b1aaa04746ac829b09c230dc03c83cf0172338208ec03d023235540b786f502e2047428984d2823b00dc6a88d370a82353469f8e731a223db41b9866a823304540268d53013203761e0815a81330fa414b8c36809b026401b8d51009a353c1f6805900ea00f463780dd1a9a401c1dd81231aae15ec2ba8d3f1ab202d41298eb50c421d4407ec03f186d03766aa8099006e35440268d4f06c20fb4225803d18de0fa461b80ad0ea2188c30f86390cea1a941ea80dd024603d404d8cb3046e3a4421f8119023a1afa06ec03715c22ef41e18d570af615d42f786f32006013c272823304b902666aa803d18de026406e8bbd006202c403486170c420fa40a540dd9cd2026604c80ad01621e7461b4099806e35440268d4f07da0d846a680990caa18fc30b803d18de00ec02c807500d22ef40918eb5049603d465980b701ba03f403b85771a960c540bb40fd806e0faa04cc6a9007a31bc01d8142809b00f470a83b5157e39bc23240379db20f9461b804d19e600f463783e31a9a00ec04c8037177a401c07e404d809a0f8c04c810702f23b648034179807a02641f18c6f020e2ef46a6803b01f905d605e84410c8a1ae477a411b81721aec3384099809a026467981791aaa046c35b8ce08237026467981791aaa354c113816d023618e4133411b8cae046a04cc2991db208ac6a78d5301de32cc21e803d18de0d6c1dc829d013240846ab83f502e90aae0778cb28133353c1ad803d18de106c02c803500de02dc21e82231aaa058c14e902105da02642788c5d1db61c5c31f8645052a34dc35486e1030a0e1428d8460853b106c01a90410d61088e3a68e1d0db105e66a980ad02a212740bc83e30cae353435986d90445051601e8c6f02be05940a28cf28533354c5de803d18de00c41f283e3186e35341e380fc84433b4c034419b80fe0c4c68882211a7e098410c8ae10bde0c141f1819a852f0a5c08a411980aa00f46378035010614fc08c824b0aee352a14bc03d18de00d407e4237807a31bc01a8cb3016e053406b82370c7203343a8809b0c3e11343528b6915ae09ce7948d4e846f00f463786230ea1035e01e8c6f1d223efc31f403787a20f8c1f282371a9a30dc31186250c4201bc05686750cb200dc6708ed904e500de01e8c6f089602e455e803719ee2aec06b42738d6e353c02c803d18de35544af8151025a3ad462e824b196605943e84267807a31bc05c8d531d1208aa11bc03d18de0f940a5c751186d046e3e8803d18de192c338811b1a7e1bdc13282de823700f463780b90296192c08d84670fa208dc6ac81bd1a9609ac133836f1a9d099e0a5807100b20fd4166423784ce09cc69f81bd1a9508ae1f18d4c844f05c401e844b0221088e76c8d4e837b02d476b413d8db218dc744412d8872110406b8d52806700cc07d41159cd22ef2087cd5904a634fa07ecacd01561d02076c3bf0f9d00f6076803d01fa33ca080c6170d52050a026c3e5186d00f601e80ed02022ef4058804d027a393a026c04d1a9a03b40808bbd006600f461b80830c4618647618acd1aae401c2998f5907d500f6076803d08c9013602680ed807a354c70889d2809b00f4232805b007a1f840808465009a26dc2b180eb836a1bca02dc53520a500f6087805b1a9e0ec4570842d0b3a169401e405b821e016c6a980eb1a9a3d6c0de40eb821e354c1c780eb01da2ef41e0800481f30f0411140eb81d6043c734811481d7043c6a9812d07d20f8c61b8d5101f203ac5de8cb3078210f4111ced3159904b66a98d4d1eb6384c09680eb1aaa3384659843b161e1b62087c42b1a9a04045de841101fa33cc08783c9200e355c70a83b50a5e15ec26286f2837b38546a783b9041a10f421c8cb31aaa05b424d410f816200cc03486170d52043c1c08d4f06b238520d9c5791a7d05d62ba8d5882b70ec46a741458eaa33820a1c56b070504e630c8acc8247053406bc0f51965021e1e383cb078235346ab82371a9d01862fa8d4a80bf3b2c36540478b7a306477f85f8805f017c0178047069a0184017805f053220fc0438047027225ec0f981ad18162b1c33e85190c821c3c56f89571c4d0186030805f005e0ac441f80870006011c29a81430da9018602f883f010e011c10c8061027221341ed814504ea12bc2be855f06a5018602f8047069a00ba02fc0470432021c003802f056220fc00186f102b6035c02f8535113a38545098123038a018417c40d7805e011c043829101ae2b1c28c8017008e00bc605867d0e0a133c2128122810f011c10c8087018b062c2c34087805e20fc0238413010e0d340624087860a00bc1588e51098602847e48414805f05d40178047043213040c580870b0e11b44ac4175805e20fc0ba4145907e0c9209cc83f063d0186091852512aa12244a7402f907e011c10c802f101a001c03084130d9e11b40624061901a14640608c2d107e011c36a8143036500be0178061186620fc02386d5098606cc09c80c90556050e23687ea8273011c0d284c303663a5433b8e870cfa1c3c26181b3008e08640c585e90b0e1fac25781f30391018602385e902860184261831d036606b409c8f6280c320fc02385e90b52394c030814509563d8c38386811d2a0aa415786f1052e0d5c38d4145907e011c10c897b082a)) (q (ReplayFast.packedGroup 6 0xec40044027800233cc0838e69000233cc1558d531a9a39cc688803d18de106c01b8d5106ba00ec01381a9070d009e01e8c6f016e015401b8d5106ba00ec03a86a7034217fa004c027000233cc00480371aa2353c1b0803d18de03bc5de80f10062354c07c83c1186e025c1f486a90a0e3532013c00119e600240788d4f1aa610e46aa8027177a353c6a983c1000233cc004815f009a40540008cf3059600cc61b8077006901366a98e110edd00d619a86648067000467980371aa2353c1b083ed159a384c30a86fb08ce17d4352900307ad009e0008cf301de00266a7800119e632cc0048027087a041c6a94027801232cc6a780271aaa0004679803d18de041c6a982230229009e65980270c7e18843248033006a01346704035800233cc01e8c6f00f204bc3ad8c371a7e00d40578082809b000467981630e2e34dc01e8c6f016e3bf403040339a9e00dc6a8836107da32cc01983af004e18fc36283d5095e2b5c004803d18de02dc02c807515c6356427d853b1ce6344401c8601030e01340358ce0809b016401b8d5100ea00f463780b706c200e4300803d18de00e4310800119e604bc61b81a30111009e01b8d511a9e32cc1b083ed001200f463780b700b200046798075017a2aec0ab8d5519c2352c7398d110072009c1ea86c70c0a061437d8d36804f01e4270803715c214e40134033807a31bc05b80371aa20d841f68ae10d621ad43628e1b07aa02f455d81570a7235546708d4b00f21384013d0030ea60bd42f98198801332cc6a780371aa200f46378bbd006200cc01380090c0d009e0198027177a32cc01b8d511a9e0fb41e18d57000233cc57083e90bde013461b80ab180204c46704033804e2ef465980371aa2353c1f6800119e611046aa803307420f0c7098d5708ce15d40268ad700be3562019cd4f000233cc01b8d511c26119c1f48ad7186e04e43634027807a31bc5de8031196602dc01b8d511a9e0d841f6800119e6353480381751aaa384c2338ad70d8e1aac0a140098d6a1ae470d861d01263172000c087001200040a880371aa200f46378027013230dc05687510136188c30f848d0cea08ec7488053006632ca04cc0cd0131009e04c80371aa2009c6a6803d18de00041f780b9186e033657080b081730d743a8841907a502c609b85ee813300dc6a880271a9a0d74000803d18de338423582130c9e1b34249406980d2033204ac53308c9021e01b8d51004e3534000803d18de2b846a9809519c202c42338099010d02c66a9803d18de00dc6a88001004e353404a8ce107de0d7404380b10dda1252058c165091600dc5708439017e353c70a83b506e23dbc23e82a0812b02e42358e8900d3174c109400981ae00245de8273025a0002004c0271a9a00241e480b08013009c031824b007a353400081710012353c70a8023015203a40864009807a31bc01d809500d2185401b8d5107de0e6478980091966037469f857909e202c2074c0371aa205943c8814481af025401e8c6f004e353401d80371aa2035c65980e9177a03b46a79007044103b61258e15076a083401183c91e0e355c6a5850904be3562074c0d71966092c0138d4d007a31bc07680b919c201e40b287231a9e08341dc80e881db035c65980dd1a7e03b469b8259057103b606b8cb301ba34fc12580271a9a000401e8c6f00f615e46ac825f1a9605ac3918d4f027a03a607a8d5281bb094412682531a9634dc6ac807b1de1035e01e8c6f1d2203745de80d701f9037670d861b012a009c6a68ec30163355c026c57b0aea043a013c171007a009c734810c804f2b84734804d19c2009c23380999ca604aa013c0991cd22ef406e8d57009a33840588053006e354400083ef02a201d41d88d4f01d20e840138e990dde15d42b28d5881d339a40268ce1004e00dc6a88e69177a02c4029800107de054403a86330d32125a013c16500f2009a06ec3c302b501365de80b1007a31bc0188053006e354400083ef02a201d423582130c86191c312862f0ca6092c0bb833b04f634fc2bd828d01da08640408c36806703d45de4027849602a2000cd55009a00dc6a8800107da353c1f88d590066354c01e8c6f0762353420d808702da0ed470a863d0bba009c2188d5713be03040744087807a05c408840339aa60ec46a683c501b900060198d59009a354c0008087177a03ec08ace691a9903ee0198d59009a354c00083b9078a353c06ec63d1aad00060198d590232352c0268d5502e200f407d800101ba095c38b816d022100060268d53007a31bc00080591a9e0ec46a6841b024503ee05a81b281bb00cc6ac81191a96053c01b8d5100ea18a432981bd036500ce08c8d4b029e00dc6a88075007a31bc12f80331a9a047461b8035015a037408a805301f503760198d4d009a354c0a580dd1779052e08e8c37007a31bc05680331a9a04646a5825f0abe053c01b8d5100ea0ec46a780591d6a1884739819b0ef103ee73680fa823b00cc1f48d4c806704646a5825f029e01346a980371aa201d401e8c6f083600cc5de811d00020f3c07e4123806e35441ae803d18de00ec1c086ad0c76033208ec0371aa201d40268d530232352c0a7825f00662ef401e8c6f007e30dc0568fbf1d6900ce02983c7016239b40194119809a354c01b8d51007a31bc08c8d4d0076106c1ae811d177a) (ReplayFast.packedGroup 6 0x4ce38c82930d1e38e4676412f9ff220d2096cfab037104ae75d8248805700ac1518204824f16a42de8dcc8247178444141198e76391208ac2e109e60f1c1e08d62812f213c08c80c7022a0d44409857f0ab2112c31a8b01039a067c04b82888233112c08a83510232048c409853d18e60de421a412388960e3c21a411d8e2e17e208ac44b005e035421a83790232204c2f48351071e0454002808b1d4212d47c1845709aa1c1c0cf88b5058226ba08cc45f08aa083208ac38f0a7904460eb8bae821f16f41d3410d9d2a0252080c4ab048d03f62ae858281f703042e640f9895610dc0d4851f1fa503d622783aa81e33d4471440839382020a077c1531e1903b60fc81b080b7016c00240e9895e1942071c935038a032206ecf911795035e25f856720ee20e2030c17300c1033e2af803c819b15d401e40bd8ad200f205cc4b91e7e02b60ea82c6813710147a3900d0266330204cc8051fc2331a04bc5b1132d025604c8985012a30ec4aa809b130214842d885cb0e561b6c399870d0cc21cb43688097005e00c43d287a912da155c1d082f11c560ba41bd837f016e056405680b70f4a1ea4103863f0c020a545a740ad8742071420081ed03d6140c12983f700ce12c4301409b801a1eac2664099801a14d404d89811866026204dc9550a4a13bc0068535012e02540188955185a25b41da844f074237746dc810b182a3e4410a82d711ce0c846034097812e2d2c0064097834a21e204ac00d012a067c06740959f1602544c289550136025c056898110f202e413a827d1292025c3d5832c817314b42d885cb0e5a19e443c8ced0b1e1634157872b0db61ccc386866105621ea40f581ef0386019c4b683a11cb613fc22483f702b2038a056cd990019025e04a898512aa14b404d800d11ce16d42e5872d0cf2025c4c084b70ffe3cfa04bc0ad012b003429a838d1866025c04a40ab97b617545f3409b801a02ac4c28c3301562614006809b012902ae05c8954801b25540558985001a02e622b896c801b25fc05589850142255429380b9018e13544a48f830ba221e439687371eca1c04351817108160d0c0cf8275191e402c4c18203001902e60d48b3c815725fc0558c1d12aa25fc05589810b820b5c65385db12da00c4017844b075502be0d4827d14f20792056c83f130a148c47381c509de0b6c0018fe3000206a40e8897e812b02b404a897e815b2604473853512aa241c4b683a11f222a5a055c0ab0a562552055c8e71c4a260c05089850156025604a8980815714cc2b3883d0f8e15f204dc5310133320c5098367012f09c4649409592aa149447385b9038a27740d4851b130a19ec342870b057636c4280409397060eec5c2408990de1fb44494087877a2c32041cd0b1a120ef45d1407d8e7612643cc407b998613a203cc91719ae22b2035c4af06a5018666a8cbe80b313c43c4401d99d2016400e8785000d017e1b6810c801f003c7e087a6803b017c1ee801d0932018403587bf0e2901ae03d80a880c3016402f83dd00c2082c03d884b003901861088d031061017e72985971332164c2cc85ed00f61ba202cc059060617bc7e48fd7024e017c10080a880bf1664181833105ed016602c830308f617bc18185991aca408c37a82fc80b301f40ec801d06062fa423e40578a4a23f2029cb4b031501363c08e4480770714000403787fa060a01ac30b0122015c1d440318062288401b8c33006900c60188037185a00d2018c4cb006e16a401888a90a66288c01d8aed160a20ec4b1403b807600d6489805318c600c4454804d060e00dc01a82d9000237c41e6824080a700c44548037009a14cc145857d0ace28944eb805310822882029c9130a563892026c0370ff21f4c0268a211226014c33d868480a7013451089a3122600c44548a231e76258c181851f052206a4562805f144a0c341408eb0809b01640cf80530099017e5118c631505016601b8535122609a42768a231f22275c1d9880b1419014e01b87f90fa501364d18a23006e244c2dc8c630522301c33e86770e1a1a0c79d82bb12c60c34722855f0a8e33a451040359226318c1b18035006f00c445480371696288201bca27014200dc3fc803d9136242480e4037807628942ef8a27018200bc2af8037144a1fe457684cd1446275c0528a0c807717143fc889b037100de75185b3141900d616c8000806300c441f89a2806300dc0188913006a258c18785e3005e320201bc55b144a15745108035006209f448989630d1607c416340358062244c01a8a270b6a275c29685cd0e5a19e466b4035806a00dc2ad864d144900d601a8031122600bc248403784fa00c448982190a3214d42998a211446318c0d3900518fd00d62d485e10bbe285c51285bd050500c601a89630062223451240358062289410c87f9006a0a4c676867d0e0a19343e9853518fe288a01ac031144a289c06082dd04323e0c51087e9144616c42e680338e5a19e4613403188da258c29c85df0ab600c42e0802f05ae30747ae85d91446288428c84af0a1500c60178a2706a23a8c19786890b62288a013c7d3134100261e383b31a39000600080091c2a0dc41da80331a9a009c5de803d07920f1c6ab8d5308660252000c027177a00046798ae100622b3439c8c36806300dc6a880331a9a0d7401e8c6f004e2ef401881008067)))) (q (q (q (ReplayFast.packedGroup 6 0x13341f985350c9a27c41b484630c9a27cc25783f30896016c09489d5005e0b5c482820d05220fec328811306f23a9c44c40a38ab60a4c349403380663ffc0024033800a03445a587dd113226544a989ed099a27c42d880a313aa116c01985ce8147226405180ad08da27ca06ccb4b000903466748004819f301c0d74035806a184c20540b3838a149433d81a914f902ae0558be48147105c09d409b9a32087410f8d1a810300ac0a680b71d22182c31f86750c42195c040827902ed023e65e80f71af101d6064893b160a23ba039c0c9041e038c24680718076249a037cdc309ea36da036c39f074a0832029c0a31b6900ae036802b00a61cb403780fb0b620b9426680710056014c396806f01f616cc0608f83101d01c601580530e5a01bc07d85b300ea1d8c01580530e5a01bc07d85b3019e01c403980e50f42051440740758056014c396814280df033c01580530e5a1bf40a7405380ea067c029806f011e033a037c09b00ea067c037868d00561c643bf85b50b9a214c0508138813701bc346802b01f616cc38c87a080eb026c059867919d201d2059c05301ca033a04dc06f0056026c34686790e32034204dc0b301f5014e04d805281a3301c3bf40b38cf237d204dc09b00de00ac059882914aa203a059c02b174a0144172409b8172033a03ac02b014204f2037c0b30d1a19b4067806f00e61c6406880750eae1a8409c84b902663cfa03ac0d101661a340678075033e026c09c838f053d026e05980d1035201d634687190056104437286790e02033c0388075055e0aa460380c70b1a163c2c2877f01da030409c84db1bfe0de42f4809b08ea1e8a068cc9b01671a34067806d00a6034438c879f03b202cc5a587fa816700ac06880a10182014c39b86a30fea1b9433c802b00e201d4059819f055212d42c785e908e9034602987370d46033c06c80d1023e0e5408e411f833e033c03681d907ba1a3433c870100560aa409c80a10b1a3a9c060820881a301d403886e5103e047c40d80b3819e00ac068811d0166028208fc68d019e00ac036807500de0f740ec81390142024481a80c118bd03665a5805380a619b4068806f01b2047c804875e823f0364336806f00e61a8403a80710dca207c3b2868d019e1c643c3875680a71b94346807100ea014c33680d100de01cc11240d98dca033c03880750ff6207c062881a819f033c015835101b2047c79340d9819e00ac22e877501b23e2c40140d980560d4409285d10e5a1b94346807100ea207c410801d01b1049604b802a823f1c4c397811e819f00ac068833b000601b4092872d0d1a1c440a882e502a60cbc06c80cf025d054e0a882e5024a1cb4388868d0056034419d800302a60364413812e82a700ac068833b000617145cf823103f504be03a8073025d0546092872d0d1a00ac068833b000601b4344832f099a04e20a7c19305c9050e0368142828b06a40cb4143899a1bf417240d1907e034209ecc070f1504e638c87ac823b1b94346807100ea04e438c811c82731a3438c879e82671d5c37286790cda01c403a806f00e6067c11482a90bd2156c2c787b508ea1b041ee87a2825f12bc2a4411d903e1e8a076c0ed0f3d014e3af8719103e1d5c029876481b31c643da40d181b203445a581a50eb1036601580d90f920d4408e87c1024a1cb4346812f1696001a092c02b06a2047e04b85d0823b323c7ab8f2681b300ac038807301b21f040508197111a1e5a06cc07100e6065c674879681a306a43e040b1891a37bc1ff85b70742114c662402b816220d4068882501b21bac34a802b0e321eda015c0b1005606fc3c940db823e07ea06cc0711d5e205a068c0b1023a036c05887cd01a21dec03880730e32050c0cb868d018e067c34e840a81a302c410c802b0f2604cc3a187b6805702c441a806d02721dec09e87b7028a00bc242882501221dcc7f8812501b203440154145816201d4039840d10ae1fdc5a58846827b02c406d82d30f9904e606d80b10f9a04e41a687b682730c14058806f00e6335c33e86410d423f2442340b181b639447aa85bd016204e409e8c19028a15340dd414b980a40041f0413d82723d54058813d028b0f94565413d8b7a16a40dd854d1c8a05bc23b4139816216f47aa85a9027206ec2a68c191c8a1d4c76241398162051435b88111d1e059c09c833881633d542d4813d0162052c7aa85bd00e201d40398ce5037609ac2a9807500e201cc6728f550b7a15a40dd414b9eaa16f4038807500e6052c6728f2d0375052e7aa813d028b16a4058413d8b7a16a403a806f00e6312426381bb027a204472280c30a9609b209ec5bd00de01d40398c490376131c2d48ec504d6059c3a98569038104e6037807305ae311a097c7190f2d036e036807100ea036c097813d104a398c403881f0dce38e409c87b706020c8c1a7879319ae18b43bd413980ea01c406d812f027a20947318807103e04e437541439e7a1c6209ed05100da0b64231813d10121f6c3fa83fb0fbe1e8c38c868f0da62b9c7ff881a827b01b416c905108c604f437586950e321f7c09e86e70dba1b4c3cf87a10f360ff42468ae705e21eb412d82e4827b01c403a881f1bde1fca09cc6950e31047600e87b681b73fe406d87b70e321a443878fff108e3c9c143885681b70c041918479024a036c090811d05f5) (ReplayFast.packedGroup 6 0x1647aa89aa80b3025c3968679111a3a544a240578f7a133434489a500ae0cbc4a280591356025c39680658cf2419a02cc7bd0fa5015e3de84cd134a02843e989aa808712ac29285b90cf61a143858e491b6235c2015c01d134a06a427789910f7a226c16b899f076a0e846938f9d01ce02a200ec4ef132214d407d8c2d076a23cc405899e803314d4000c05300423ffc001811301ea01bc07180590056007418680531ffe03fc1bc818f022603d4010806f005e010c33c86d11c520004479886100322462000c1c500020b6c093880b19ae2252021c02b00b216dc00e830d00a600847ff800301fe0de4021818f022603d4342869d0d7a3924032812700ce23c402b8de680cf0cfc6bb8275047a217a032c86f1aee240202cc02b003a0c3402980211ffe000c07f83790086044c07a806f005e0324612844b00b21a1434e806511fa35dc4354065805e16ec03281330691019619f8d7715b603c445640598cf21b4471480788057007418680211ffe03d401589b3124622e4148802c80573ffc01080f50226014c0018059184a063c0939053003a0c3407f804300de00bc01588f510c6249400cc27d0ab60062015c20d0a4a04242258103038a2a5c06e808f18f233f4036806500ce02dc0a6802b04960fa41468c410102352202cc2db00e1007602c801d00de008407a81131ffe014c02c80ff06f2010c0c7800301c6119c01780890b7a414c6128127102239140dd8103091612642af8109024204e407489ef01da049408f88e110b630844714125924a24343e18918823f0a4c236811e81db23ac435846d127903a601780e90cc603b4097812481d30a4409d880b025204f409280e9129d04f61878ab5177e33d43aa8c708277083429280ad10ea357a09cc1390276223c64689cd12960f6c5dc81e91a7504ee148889f0276251c443806b136904ee405899d01d2264209cc8f100ae23f447a83a101a10486722855f005e048409988fd10ba237403588fe82670714148899b1366223c4d38b4719d90486408848b005e0484092813311c223ac46f87c311c504ce2ef81c5025f416c43e412592b623b44b9880b13150486408848b005e0484092827d034a309c33b86db1392243449e892505e22462092c8a11176235c405886c82430a4c2f1846d023e03b6187851301da076a08fc861083a03a4431408980060b6c06481e1000205f404481c5120211b447740e38896309416d80e3000101667ff804302260164274859b0bf215bc146801e80b3014c0108fff000603fc0c780f500de16ac6338e6b09c60d2c1db805881c7032407181c5105e249a07fc4ed1f72139c63387b10b42166c02980ff0242361207fc0a90e7615f413285f8809707142db8291180e19f433b870d0d060c5a021ce6909ce166c2d584ed09ce16840214021986603fc44d806f13a612f4025811f024a04740108fb9039e211467f84ba824b0b14025811c823f168c0e585ab097a171444d85a505fe012c03789d3023a3ee428884ba8097171425e806f113616ac04f8337173e12640b1816d11160b440e385a30396047c0258a52823f168c1c584ea823b226c0544113964e03d413140ff80de119207dcb27127103d60fb84cc80e70f0c1dd8c0c80df0e3c0378c970b42101442885750cbe17e2037c59d071e325a02cc5c30b7a03242e282db06c6016400085f100e601ba025c04b19bd02e66b4835f1795014e05c80f50ad20b1c25c805310e203ec2758f8f12162b0a07dc3e31d7d03d677685690f1a1192029c9331dda15a43c682db058e13346f880011d7e3d6407a80c913a6014a07aceed0ad21e344e982c71dda13344998df10972172416d800101ea336414640f58972363c0e581dd17e5025e06085d10b92274c06085d1012e223407d85b10b5e0a247c582b6805700ac305409d80560272059c02b050902be6ca8f370a5101c603880c8814f069464240638aba29da004c00901fe3d5467f89b68013018c7aa81a90012016c28e80af0aba3d8c3838681099606d405380ff076a302c47b80f51239018e059806281eb09f41d08d1e80c7016c0538f5500c606a400480af076a132c0da80ff1652044c07a8d2e82273d542658063036a06a4594805b014e002405783b501fe175469380f5874209f44d640af80c600247aa805b0b7a02bc72c85d5080600bc45380f5116502ce2258e58815f018c7aa81a9099606d400484ab00b6147405389a110ca19ec01d85b90166071438585d50a060f0468a40638c9a016c004851d014e03fc7aa81a902261c1c34080631112335c61688f680c73d540d4805b0012147405384cb036a348c1da8d31074209f44594009814e047407f8f5500b6132c4dd88c3035a06d4057827d00c6348c68d85d51652002411f411d8a56016a053c0a70936404a053c0cf014d03f62db80fc823315740d68fd3180d033e3649012814f016c2958f550352029c07f85bd02320cdc199836b02261c1c34080ce8233016c2958f550352132c0da816101fe39141da857519de348c6988d2b067a26ec1d089ac81ff3d5402d84cb20a206d40d48aa50a5603fc04f8161065626dc1aa85d505aa042c7c88f4f1a45044e6478a5d084a231207fc39b1f76046207bc16702d22042079c0f31b4a085a076c0ff0f1d034600085d51add02b6292832680b700cc00287dd13ea)) (q (ReplayFast.packedGroup 6 0x1fe0058e53010a016c4be829300de3e2c03f8a5b118e17a40d68e950cfa19dc382870f1d0e375406485c301ae02645304035806a045a042c02f00ff002c72985ef084615444be8309118e0a4c4de807f0042296c040c55d1bb101fe4be8293118e24bc187802c809f00244dc4049946e11744594041803225e2014c0191255002e03f8041089601242f68029001600fc03f8249009d010601485ed007e383c0208081020a051a040c5ed00522bf4083814680ff39cc014404f8b5616a42d680a680533fb40148515151d00a6014804f0a2a0ec4585404f800a0f2428a8b190aea14542d685ab0fc201fa014c029000a145402740298102002c57b81e300522b52040c5ad0b561f8400283c309ee2c642ba807f8b2601e40668084809f18ac1e383c1160d01267f68ad88053013c00585ab0bda06d478b83e90255002e0408049005200142d585a90a52002c2b383510a2d012602480050b5616a403f85370a522a547348e0f161a00541db8b130772212458c407f8af601242d585950b52316476c854f1e522a541a8800b036a10bc54040498b5a16a40028087076215ec03f84650091021e00285a90b5a15ec0438b130782119458c40878af616ac2d485290af23162014c5ab043206d4014407f87960f1c586404996160f2458c40298092086400285ab0b5215ec014808700fe02bc2bc835118b210bc1d88f2901a101fe10c857b00fd021e2bd80050b5616a41da852916262a9c01f83e9010e2a52014c5ab0b5200a2024c2190b5616a402480298af600a42bc8c590a52020203fc5ad0066028a014c2611c2a3b641da80291e8a0842024c07f000a036c26f80e300920f0c7348a85043e2a02040c5a90b5a15ec04040db80fe001406d84df01c60eec024c0e5043e0122072c57b15b9038e56a821f15e5036e569821f15e103664bb8b5681a32a041e48ad2814f00cc21740a38b5616a42214035818e00d2002c0a300320012051c0d9000a008405180a70115028e00280d911461fbc7e484cd01ce01bc18280c914120074017895d095e028a053c0e70009009e018800514fe283c0538915006628b43fe80270fa628a41da81c50a4a0e840688d6c814f00cc5168c2d0ffa0332044c5691f5601c629b806c806720fc01980a10116039c7d5801d0ad201b428c8f2d00e20dac1358d9513c2173439a86f90e5a19e42fb8dbf091600bc4bb8e0b093e0222038c0330116007438a812c806700cc44684230066007479683370ad217dc062849a80970e8c36140338066091406d8422806700bc04b872d000e19e401080330d861d3c02580710ab2419c43f40718ed621ec469807100eb15b401e4071812e1cac46884af00e222da025c0970e5a19e422e80398ab6309c4c34033925211741d1401d8b8a170c2d780e3009620fc00180a1006600c400e85cf0e5a1cac39a86790dca1a0c37c80a7122a28a45078fcf180e00e403a8a19091a183c757812307fe1b7c08d84f91d9100ce2e2804b014220fc00180e3005e170c2d7859b00660ff405385cf0e5a1cac36886e50d0610842b4854f07a211d4237848b1c060c340728a631c9224c2072cdef124226c424782910f063e9a053c04b0b8a20fc07380028067171441f800301ce171441f800300ea00cc2e1859b0b262e5c5278a57146e26e449583a1088a1b7c72981f1068e276203ac59b0b3a41dc2f88f348097012c03a80e70b7a170c06485c5123607142d78b4b146622c400084af19ae146433e8573063101d602585bd0b8603242e285af00ea039c5a580010a3203940748975117a293415f83db014e01ac13b827f0ac23002074c2910fce0fec0748881131e1d2c66b40e987f6071407488a311b60e8425787210e16140a074c3fb038a069461382f90cfa19dc33086831daa07ac72484af04ea0c341d689d081cb249c07288ee81cf2d2c02940e592822d2c257886f00e219dc613407599d2012e2c9804b1ca616f44c485c51276164c21185ef11aa0c241a689ca809701d42de85c30192039423f85890a3e06a4255859b01ce0fec712804b1466157c83b40e78b7a170c064851f0b3638941778a4c81cb135c2f280f880eb16f42e185c50b26382c729886f0aba01d2071c5bd13a503760ca81408137346404d821b1895023e2ba807881133f6c086408188ca057203cc7810bf100667aa801880e316dc448406d8afa17e426985f680c712645cf405980c6291c5a5805880c701b403180c9012e1cb433c80591ee2419c2ac897101ca292a036c0a10192018e7aa805991720164523807100da06b40da855d0056248c21b806302321a040178470805706b416b8ca7159e00bc015407180b2291c295820c80db016452388b908ba032202cc8b9003201640644063852208645208063148e157422e80c9193625c4603867d0cee38e43878e8700ae28e406285bd0132292a031c059155e032202cc06f1422290422d8219034a2e44010892280af1784780402b835a018a00ec057134e01644d2801d005623cc02c89a500ae269c4d582db0006074401d402b80ae269c015899f132226ac2e2889b00ae269c3de81b9007a26a4033c55f014901660d4805911e602844d58057134e010c4c8405980ae269c2558059135215640338c511355019e02b802b134d016602b89a700b2221421287070d02309c446894480b3) (ReplayFast.packedGroup 6 0x156c0008039005211b403580330abe01e2000c02f00a216e466b80f90cfa19dc001870d0d0600047248519061a3f646b840359c4a3a54014402f8d1200bc13280cf202600d401e81cd1fae02a201ec23917ae19cc01bc00f093500d6344839b0d123de4017c56d0afa14cc2978003019e1a2437a8d95000e12b42ef8519006a02a401b87e11f5e3f040698009005e121412340358ada15f429980cf0d121bd46ca80070a5e000c28c80350b860ca444d871505b600f4739809b04862bbc016403d8ada15f4299889b0d120ca416d826f0a5e021c07540358d12033c2b680770fa600fc01a803d01520f94194826f04d63d1416d8155000d00d603b868909a6404a001c0030069014600180c88097000c21740438006032a01cc0030f2900de00188368067000c480402f80061df2016c003110100a600188ee804b000c3dc4023800621ba003c003010a1f9c4c78293000e009400d8022804b000c41f89d1010a263c149817d00522d2c01240298006001c042898f05261f9c011c0350102108c46d4007800620fc4e88085131e0a4c003802302fa009601688da8047000c41f89d1010a263c00382d31281006e5a58020800f001c037802e800f000c4c78007005e0c340018005006a3e2c80e8a4d11b6157c07e86890191001e0018a6d0b8a216414980070bd200bc24280090302101446d8c9715460de41c78389006a1cf40d687cb055212a426e4007800e060400180210195001e001801b140a236c01081ad0069000e00180070b9200a407385c5011100362b48fab00d9000e011800d0005008e00384bf202e01d2006c007097e2f5c2978d9500f6018475b400780460034003808b0b8a1724532882b147e01d4002802514c5001e0198f8b000d00c603180a8804b14dc052855f00d9001e04580970e5a19e400680070046009401c802301160034469800d0ed6001408e80cf116e00f403388d0804b00cc003808b1136025c396872f001a015c025800906220142011c06f00650036019802316ee0032011cff3004a008c02180a1012e1cb433c906712e500960508097056a1cb2011c0050046177c2ac84a68047028404b872d054a028404b872d0da2001458f8023008619e406080c703523a544b481a91e8e0de47f74023801a028406080970e5a010c019830b0122008c259817b1a0a00941bc8dd3033e3fba011c0c70549003602180a1018200dc3808033001a3f0403b80231a0a11741bc8ea10eed0036050889b0066010c04b872f0062132c22e8059001a21fc2ac805700a2002202cc065006d014620282c880873eac05084cb0b9200cc2b485c500a201c201bc72d012e0282018c743014100ae1ce839f00b1009e00c844b1c82009c018844f089638445208a3f00860b5c48f40278896309428c8e41003206d422c8453004e016445280430056243a01ac093010a26246508009107e299c4e58099006a067c74a86770cfe1b8c36b86f900e628b406c803680e7024418580d510023d940b88072813302644c482930012299c2b48a4902fe001406480b10b161d1204cc989107e272c538842308da2352049c087010a262441f89cb11aa03142368a7080e7112c3078a48808310a41b240138026051a00ac015008211ac049404180e6304a00acc090776303a009c30505d500460098011002a0104153804f881e013a03fc115097607d440c82ad07720442005c00b029501a600580dc80bb002c079405b8016064202ac00b1475013e00585a68093002c2f74041802600542644029806601bc001c0a1107e00a44d8883f005223ec2da8005137e117c2e7872b0db61cb43728033000601040048f8b0189010622f848d07fe37bc72d83d11e8a271a014c0290066010464d88e88083001441f802905ba010400185190a42017449b4041806600140148f8b12620a4c22f8f25169d00a641f80030a7200142da802900820c3c31a85cf068e1db45bf872d0e561cdc02a814d0d1a1a0c35182e31d920cfc05d824f031207f405a86670cd2143c33a864301de037c04e839d1285010601480331f16326c43d40298b6a20fc01980030432035431a85cf0e5a1a343728fab1936208c25183d1192e0f9c014896f012a37bc167800880530c3c5bf8d9d05c500260248ff900120124034804e8013012400480490032016c014829100822304056802d1ffa295a020cf55009100a6020802900910106020804900d23d54460406980320122020c0490b8201a44468f2d00820c3438140698092006410c8a5908da001c0204049801601fc034803300de012449580970e5a1c4434685c511363e2c460881d0132394c0dc897914b207cc2ad84af0391012604c805b00fe148403480331f1601bc7c1876710ca02f4024409980fe00cc7c5805b0132149c0288f8311850266034807f00663e2c037883f137224ac4608a57012e1a243968737061a0cbc33c868d0d460cfc6b9897880d301fc019806f107e0ac40018fab0132028c03482f314ad028e04c807f00663e2c02d852700a232a47f1409980fe0ac402d8521014201a6005807f006620fc2f783050b6a3e2c208806f137223044bc82931fc60c3c15e8a9103561cc473a80b700d1021e0058e0a810b002c7294049918a01fc41f8003012e1cb4380835111823a841bc84ad0cf21cac0198b5d000e21dc76a85b30091))) (q (q (ReplayFast.packedGroup 4 0xbc00c800f0052007401980690026043c64f801e804f009c1de828e806b02ac5ef83bb17c100ce02d81b70e520a9c264804e8053004c00780010b7a00a40b083a680530004201800108c600042de8029207a391200ec013001e00042de801c805300042de80290bae004c00c80330812101c0708cb91cd201041b640339c5a0002014c4630001009e1e18014802700042de8fbb011e004a011c055072d004e1c88000801f000400c800f000216f401480230aea1cec2eb85d902c203dc24c848102060f940094023800226dc0148049010e00bc002802303ce16f400c8c1900da270c0da8033006a10141ba819d01860fac0228e3b01d6042401384ba806b0ed42de80390262120c1f18035020e04142ed4035806a001201cc039017e1adc09a83eb1cd2017a01cc005027e120c1f1822d006b06d407585d500fd00ce09b83e5011a0952014c5bd00fa0132011c1e7000216f40dd841f03fe06344168b89008e012411785750ee2175a00ec36b129a2bfa000c02f000216040e98f910bf2007403787be8003021c01780510002014c2b481b50096008c2cd854f1eb214a429b8d311a2e13f4699402380a600bc0444001805e014400384af000201bc29480030096010c7e980348003007401780510002008c01d883f05b500060178051095e) (ReplayFast.packedGroup 3 0x12003c00d000e003c0018559005e2c14028400f810a006c000400d810a00047d5834480170214000801b010a00042e2800d0016306c00b8025000e2bbc001400b810a000444d8031010a1a1c000c001001e004c2aa8579005e16f401985d7076a007c10c85d9005200742b7805d021e278c07b81610292002c00c801100d20014011810b0106009c2fa8014804f020c5b5844b0bf6009c01a80b504a20cf4059802b03bd009e2fd81df07860ef405c8d8719ce39ec39f40158896002400a802703bd005601a8015016a02e44fe8b731716305439382348067000400785750aa9007e00085bd0bae176408580010b7a)) (q (ReplayFast.packedGroup 1 0xda002c003005e02140198087004214da000c0850001000e04280010b8a306c00580090bc202140178051001e000c0438007012a00b424281010a3a) (ReplayFast.packedGroup 0 0x40018005003215d40668c19013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26093 : (runProg 6 (evenMask 217) (s26093,get4 s26093 0) p26093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26093 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4571,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1051,(R Z5694 u100 100),Z1051,Z1051⟩,⟨(R u57 Z2097 57),Z6852,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3319⟩,⟨⟨(R Z268 u14 14),Z5233,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1196,Z5974,Z1196,Z1196⟩,⟨(R (R Z2345 u110 110) u125 125),Z7116,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u76 Z587 76),Z5441,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1530 126),Z6570,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2635,Z7437,Z2635,Z2635⟩,Z3776⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z5567 u112 112),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R Z1734 u38 38),Z6770,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2939 57),Z7636,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z5768 u112 112),Z1088,Z1088⟩,⟨(R Z2159 u58 58),Z6880,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3373⟩,⟨⟨(R u71 Z325 71),(R Z5254 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z6070,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2477 u64 64),Z7156,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3618⟩,⟨⟨(R u78 Z629 78),(R Z5475 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1582,Z6715,Z1582,Z1582⟩,⟨Z2674,Z7518,Z2674,Z2674⟩,Z3835⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5609,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1773,Z6790,Z1773,Z1773⟩,⟨(R u121 Z2961 121),Z7714,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4678,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u118 118),(R (R Z5797 u107 107) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2207,Z6969,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R u65 Z428 65),Z5286,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z6294,Z1368,Z1368⟩,⟨(R u121 Z2547 121),Z7240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5504,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6732,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z7579,Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u20 Z922 20),(R Z5633 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1827,Z6810,Z1827,Z1827⟩,⟨(R u121 Z3048 121),(R Z7765 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5212,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z5833,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2266 u12 12),Z7031,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3512⟩,⟨⟨(R Z518 u12 12),Z5421,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1469 u30 30),(R Z6410 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2589,(R Z7322 u28 28),Z2589,Z2589⟩,Z3732⟩,⟨⟨(R u71 Z739 71),Z5543,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z6752,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2837,Z7604,Z2837,Z2837⟩,Z4216⟩,⟨⟨(R u20 Z980 20),(R (R Z5672 u100 100) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1923 u103 103),Z6832,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7838,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4488 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4591 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,(R Z5703 u100 100),Z1058,Z1058⟩,⟨(R u121 Z2119 121),Z6857,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z5239,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u120 Z1217 120),Z5998,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2360 62),Z7122,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3579⟩,⟨⟨(R u76 Z591 76),(R Z5448 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6606,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2645,Z7466,Z2645,Z2645⟩,Z3784⟩,⟨⟨(R u1 Z823 1),Z5575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1743 102),Z6775,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2943 57),(R Z7689 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4651 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5774,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,Z6920,Z2171,Z2171⟩,Z3382⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5270 u112 112),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6130 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,Z7181,Z2507,Z2507⟩,Z3633⟩,⟨⟨Z644,(R Z5481 u112 112),Z644,Z644⟩,⟨(R u127 Z1588 127),Z6719,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u20 Z2681 20),(R Z7529 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3854⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5613,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1788,Z6794,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4395 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),(R Z5805 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2213,Z6976,Z2213,Z2213⟩,Z3443⟩,⟨⟨(R u26 Z450 26),(R Z5292 u112 112),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1388,Z6350,Z1388,Z1388⟩,⟨Z2556,(R Z7248 u28 28),Z2556,Z2556⟩,Z3666⟩,⟨⟨Z705,(R Z5514 u112 112),Z705,Z705⟩,⟨Z1643,(R Z6738 u28 28),Z1643,Z1643⟩,⟨Z2745,Z7586,Z2745,Z2745⟩,Z3879⟩,⟨⟨Z943,Z5639,Z943,Z943⟩,⟨Z1834,Z6815,Z1834,Z1834⟩,⟨Z3071,Z7774,Z3071,Z3071⟩,Z4455⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5216,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5843 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2304,Z7061,Z2304,Z2304⟩,Z3522⟩,⟨⟨(R Z545 u107 107),Z5425,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1474,Z6434,Z1474,Z1474⟩,⟨(R Z2608 u118 118),Z7393,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3739⟩,⟨⟨(R u71 Z746 71),Z5547,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z6756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7610,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u20 Z989 20),(R (R Z5676 u100 100) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6838,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u62 Z3191 62),(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4602 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R Z5756 u107 107),Z1072,Z1072⟩,⟨Z2136,Z6865,Z2136,Z2136⟩,Z3339⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z5243,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6015,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2406,(R Z7130 u28 28),Z2406,Z2406⟩,Z3594⟩,⟨⟨(R u76 Z595 76),Z5465,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1555,Z6638,Z1555,Z1555⟩,⟨Z2662,(R Z7491 u28 28),Z2662,Z2662⟩,Z3803⟩,⟨⟨(R u65 Z847 65),(R Z5588 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1756 102),Z6781,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7695 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4658 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5781,Z1105,Z1105⟩,⟨Z2186,(R Z6949 u28 28),Z2186,Z2186⟩,Z3388⟩,⟨⟨(R u7 Z339 7),Z5275,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z6194 u28 28),Z1341,Z1341⟩,⟨(R u57 Z2522 57),Z7216,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3644⟩,⟨⟨(R u78 Z681 78),(R Z5488 u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u127 Z1594 127),Z6723,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2694,Z7550,Z2694,Z2694⟩,Z3861⟩,⟨⟨Z909,(R Z5619 u107 107),Z909,Z909⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6799,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3020 57),(R Z7746 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4403⟩⟩,⟨⟨⟨Z88,Z4702,Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z5818 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z6985,Z2245,Z2245⟩,Z3465⟩,⟨⟨(R u78 Z473 78),Z5298,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1393,Z6366,Z1393,Z1393⟩,⟨Z2572,(R Z7255 u28 28),Z2572,Z2572⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R (R Z5523 u100 100) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u128 128),Z6744,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7591 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3947 u112 112)⟩,⟨⟨(R Z967 u84 84),Z5648,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z6819 u28 28),Z1871,Z1871⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7806,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5223 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5858,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2318,Z7098,Z2318,Z2318⟩,Z3531⟩,⟨⟨(R u76 Z579 76),(R Z5431 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1484,Z6462,Z1484,Z1484⟩,⟨Z2619,Z7412,Z2619,Z2619⟩,Z3757⟩,⟨⟨Z758,(R Z5554 u107 107),Z758,Z758⟩,⟨(R u65 Z1700 65),Z6761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2862 127),Z7619,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4236⟩,⟨⟨Z1023,(R Z5682 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6842 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3254 127),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4626,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5762,Z1076,Z1076⟩,⟨Z2149,Z6872,Z2149,Z2149⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R Z5250 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z6038,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2443 127),Z7145,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3613⟩,⟨⟨(R Z620 u14 14),Z5469,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1565,Z6694,Z1565,Z1565⟩,⟨Z2666,(R Z7502 u28 28),Z2666,Z2666⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5592 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,⟨(R u121 Z2953 121),Z7706,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4674,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z5791 u107 107),Z1113,Z1113⟩,⟨Z2194,Z6962,Z2194,Z2194⟩,Z3415⟩,⟨⟨(R u1 Z392 1),(R Z5280 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z6226,Z1361,Z1361⟩,⟨(R u121 Z2538 121),Z7220,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩,⟨⟨(R u78 Z690 78),Z5495,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1600,Z6728,Z1600,Z1600⟩,⟨Z2719,Z7569,Z2719,Z2719⟩,Z3866⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5626,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,Z6806,Z1820,Z1820⟩,⟨(R u57 Z3033 57),(R Z7752 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5824,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z7007,Z2253,Z2253⟩,Z3472⟩,⟨⟨(R u78 Z484 78),Z5305,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u76 Z1439 76),Z6386,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2582 u58 58),Z7275,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3715⟩,⟨⟨(R u7 Z723 7),(R Z5527 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6748,Z1659,Z1659⟩,⟨(R u62 Z2777 62),(R Z7596 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4203⟩,⟨⟨(R u20 Z973 20),(R Z5666 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1902 102),Z6825,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z3119 u128 128),Z7817,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5228 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1184,Z5958,Z1184,Z1184⟩,⟨Z2334,Z7105,Z2334,Z2334⟩,Z3564⟩,⟨⟨(R u76 Z583 76),(R Z5436 u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1496 u125 125),(R Z6538 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2629,Z7416,Z2629,Z2629⟩,Z3762⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5560,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1712,Z6765,Z1712,Z1712⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7628,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4246⟩,⟨⟨Z1041,(R (R Z5688 u100 100) u112 112),Z1041,Z1041⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4564 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1053,(R Z5696 u100 100),Z1053,Z1053⟩,⟨(R u57 Z2099 57),Z6854,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3320⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z5235 u100 100),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u20 Z1199 20),Z5978,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7118 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u76 Z588 76),(R (R Z5445 u100 100) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),Z6587,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2637,Z7442,Z2637,Z2637⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R Z5568 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u38 38),Z6771,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2940 57),Z7637,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1089,(R Z5769 u112 112),Z1089,Z1089⟩,⟨(R Z2160 u58 58),Z6881,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3375⟩,⟨⟨(R u71 Z327 71),(R Z5256 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z6078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7161,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3619⟩,⟨⟨(R u78 Z632 78),(R Z5476 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u127 Z1583 127),Z6716,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u20 Z2675 20),Z7520,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3837⟩,⟨⟨(R u26 Z869 26),(R Z5610 u112 112),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1779,Z6791,Z1779,Z1779⟩,⟨(R u121 Z2962 121),Z7716,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4391⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u118 118),(R (R Z5798 u107 107) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2209,Z6970,Z2209,Z2209⟩,Z3427⟩,⟨⟨(R u65 Z431 65),Z5287,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z6310 u28 28),Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z7241,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5509 u100 100),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6733,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7580,Z2740,Z2740⟩,Z3876⟩,⟨⟨(R u20 Z924 20),(R Z5634 u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1828,Z6811,Z1828,Z1828⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7766 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4450⟩⟩,⟨⟨⟨Z141,(R Z5213 u107 107),Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z5838 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2284 76),Z7032,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3515⟩,⟨⟨Z519,(R Z5422 u107 107),Z519,Z519⟩,⟨(R Z1470 u30 30),(R Z6411 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2596,Z7323,Z2596,Z2596⟩,Z3733⟩,⟨⟨(R u71 Z740 71),(R Z5544 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),Z6753,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2848 u56 56),Z7605,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6833,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7849,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4594 u107 107) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,(R Z5753 u107 107),Z1060,Z1060⟩,⟨(R u121 Z2126 121),Z6859,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u78 Z290 78),(R Z5240 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 Z1223 120),Z6002,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2401,Z7126,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u76 Z592 76),(R Z5449 u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6614,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2646,Z7472,Z2646,Z2646⟩,Z3786⟩,⟨⟨(R u65 Z840 65),Z5577,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),Z6777,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2944 57),(R Z7690 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4652 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),Z5775,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,Z3384⟩,⟨⟨(R u7 Z335 7),Z5271,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6138,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z7202,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨Z651,Z5482,Z651,Z651⟩,⟨(R u127 Z1589 127),Z6720,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u20 Z2682 20),Z7537,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3858⟩,⟨⟨(R u26 Z881 26),Z5615,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1789,Z6795,Z1789,Z1789⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7739 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5807 u107 107),Z1129,Z1129⟩,⟨Z2242,(R Z6982 u28 28),Z2242,Z2242⟩,Z3445⟩,⟨⟨(R u26 Z460 26),(R Z5293 u112 112),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1389,Z6354,Z1389,Z1389⟩,⟨Z2560,(R Z7249 u28 28),Z2560,Z2560⟩,Z3668⟩,⟨⟨(R u7 Z707 7),Z5516,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1644,Z6740,Z1644,Z1644⟩,⟨Z2758,(R Z7588 u28 28),Z2758,Z2758⟩,Z3881⟩,⟨⟨Z958,Z5641,Z958,Z958⟩,⟨Z1838,Z6816,Z1838,Z1838⟩,⟨(R (R Z3092 u58 58) u64 64),Z7780,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5217,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R Z5845 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7095,Z2310,Z2310⟩,Z3525⟩,⟨⟨(R u76 Z573 76),Z5426,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1475,Z6435,Z1475,Z1475⟩,⟨(R Z2611 u118 118),Z7398,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3741⟩,⟨⟨(R u71 Z748 71),Z5549,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z6757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2855 120),Z7611,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4232⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5678 u100 100) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6839 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4603 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R Z5757 u107 107),Z1073,Z1073⟩,⟨Z2143,Z6866,Z2143,Z2143⟩,Z3341⟩,⟨⟨(R u7 Z304 7),Z5245,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6018,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2412,(R Z7131 u28 28),Z2412,Z2412⟩,Z3595⟩,⟨⟨(R u76 Z596 76),(R Z5466 u112 112),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1556,Z6646,Z1556,Z1556⟩,⟨Z2663,Z7494,Z2663,Z2663⟩,Z3805⟩,⟨⟨(R u65 Z849 65),(R (R Z5589 u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),Z6782,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2949 121),(R Z7696 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4666 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5784,Z1107,Z1107⟩,⟨(R Z2187 u110 110),Z6957,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390⟩,⟨⟨(R u7 Z340 7),(R Z5277 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,Z6202,Z1352,Z1352⟩,⟨(R u57 Z2524 57),(R Z7217 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3645⟩,⟨⟨(R u78 Z683 78),(R Z5490 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u127 Z1595 127),Z6724,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u120 Z2697 120),Z7566,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3862⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5620 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6800,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3021 57),(R Z7747 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5819 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6989,Z2247,Z2247⟩,Z3469⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z5299,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u76 Z1426 76),Z6370,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2576,Z7258,Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u7 Z716 7),(R Z5524 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u128 128),Z6745,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7593 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3955⟩,⟨⟨(R Z968 u84 84),(R (R Z5663 u100 100) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1893 u38 38),Z6820,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3107,Z7813,Z3107,Z3107⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5225,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5864,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2319,Z7099,Z2319,Z2319⟩,Z3534⟩,⟨⟨(R u76 Z580 76),Z5433,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1485,Z6466,Z1485,Z1485⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩,Z3758⟩,⟨⟨Z768,(R Z5555 u107 107),Z768,Z768⟩,⟨(R u65 Z1701 65),Z6762,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2866 127),Z7621,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4238⟩,⟨⟨Z1032,(R Z5683 u100 100),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z6844 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3256 127),(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4627,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5763,Z1077,Z1077⟩,⟨Z2151,Z6873,Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R (R Z5251 u100 100) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1250 57),Z6042,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7150,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3614⟩,⟨⟨(R Z621 u14 14),Z5471,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1579 u63 63),Z6710,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2668,(R Z7512 u28 28),Z2668,Z2668⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5593 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z6786,Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z7708,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5792 u107 107),Z1114,Z1114⟩,⟨Z2196,Z6963,Z2196,Z2196⟩,Z3417⟩,⟨⟨(R u1 Z398 1),(R Z5281 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z6238,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2541 121),Z7223,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3652⟩,⟨⟨(R u78 Z692 78),Z5497,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1606,Z6729,Z1606,Z1606⟩,⟨Z2722,Z7576,Z2722,Z2722⟩,Z3868⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5627,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z6807,Z1821,Z1821⟩,⟨(R u57 Z3034 57),(R Z7753 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5208,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z5826,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z7014,Z2254,Z2254⟩,Z3500⟩,⟨⟨Z512,Z5308,Z512,Z512⟩,⟨(R (R Z1442 u84 84) u90 90),Z6390,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2584 u58 58),Z7276,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3716⟩,⟨⟨Z728,(R Z5528 u100 100),Z728,Z728⟩,⟨(R u1 Z1663 1),Z6749,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2781 62),Z7598,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u20 Z974 20),(R Z5667 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1903 102),(R Z6829 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z3120 u128 128),Z7827,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5229,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1187 20),Z5962,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2336,Z7106,Z2336,Z2336⟩,Z3566⟩,⟨⟨(R u76 Z584 76),Z5437,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1497 u125 125),(R Z6542 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2630,Z7419,Z2630,Z2630⟩,Z3763⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z5562,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1714,Z6766,Z1714,Z1714⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7629,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,Z4247⟩,⟨⟨Z1044,(R (R Z5689 u100 100) u112 112),Z1044,Z1044⟩,⟨(R u57 Z2086 57),Z6848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1054,(R Z5698 u100 100),Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z6855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R Z270 u38 38),Z5237,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1206 u56 56),Z5982,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2351 62),Z7120,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3574⟩,⟨⟨(R u76 Z589 76),(R Z5446 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6594,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2638,(R Z7451 u28 28),Z2638,Z2638⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R Z5570 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z6772,Z1736,Z1736⟩,⟨(R u57 Z2941 57),(R Z7650 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4643,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R Z5770 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2162 u58 58),Z6888,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R Z5268 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z6086,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7168,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3620⟩,⟨⟨(R u78 Z635 78),(R Z5477 u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1585,Z6717,Z1585,Z1585⟩,⟨(R u20 Z2676 20),(R Z7523 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3840⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5611,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1782,Z6792,Z1782,Z1782⟩,⟨(R u121 Z2963 121),Z7728,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4685,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),(R (R Z5800 u107 107) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2210,Z6971,Z2210,Z2210⟩,Z3430⟩,⟨⟨Z436,Z5288,Z436,Z436⟩,⟨Z1373,Z6334,Z1373,Z1373⟩,⟨(R u121 Z2550 121),Z7244,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5511,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1633,Z6735,Z1633,Z1633⟩,⟨Z2741,Z7581,Z2741,Z2741⟩,Z3877⟩,⟨⟨(R u20 Z926 20),(R Z5636 u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1832,Z6812,Z1832,Z1832⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7768 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4451⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5214,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u71 Z1163 71),(R Z5839 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7034,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3519⟩,⟨⟨(R u76 Z522 76),Z5423,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1471 u30 30),Z6418,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2602,Z7337,Z2602,Z2602⟩,Z3735⟩,⟨⟨(R u71 Z742 71),Z5545,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z6754 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7606,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4223⟩,⟨⟨(R u20 Z983 20),(R (R Z5674 u100 100) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6835,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u62 Z3181 62),Z7851,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4598 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R (R Z5754 u107 107) u112 112),Z1067,Z1067⟩,⟨(R u121 Z2128 121),Z6860,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z5241,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6006,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2402,Z7127,Z2402,Z2402⟩,Z3591⟩,⟨⟨(R u76 Z593 76),(R Z5450 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,Z6622,Z1553,Z1553⟩,⟨Z2660,Z7484,Z2660,Z2660⟩,Z3789⟩,⟨⟨(R u65 Z843 65),Z5579,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z6779,Z1746,Z1746⟩,⟨(R u57 Z2946 57),(R Z7691 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4350⟩⟩,⟨⟨⟨Z35,(R Z4654 u112 112),Z35,Z35⟩,⟨Z1103,Z5777,Z1103,Z1103⟩,⟨(R Z2183 u110 110),Z6946,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3385⟩,⟨⟨(R u7 Z336 7),Z5272,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6154,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2512 57),Z7204,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3637⟩,⟨⟨(R u78 Z679 78),Z5484,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1591,(R Z6721 u28 28),Z1591,Z1591⟩,⟨(R u20 Z2686 20),Z7539,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3859⟩,⟨⟨(R u26 Z882 26),(R Z5617 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1790,(R Z6796 u28 28),Z1790,Z1790⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4695,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5812 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,Z6983,Z2243,Z2243⟩,Z3446⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5294 u112 112),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1391,Z6358,Z1391,Z1391⟩,⟨Z2567,(R Z7250 u28 28),Z2567,Z2567⟩,Z3670⟩,⟨⟨(R u7 Z710 7),Z5517,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z6741,Z1649,Z1649⟩,⟨Z2761,(R Z7589 u28 28),Z2761,Z2761⟩,(R Z3927 u100 100)⟩,⟨⟨(R Z964 u84 84),Z5643,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1839 u40 40),Z6817,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7792,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4463⟩⟩,⟨⟨⟨Z194,Z5218,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5848 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,Z7096,Z2313,Z2313⟩,Z3528⟩,⟨⟨(R u76 Z574 76),Z5427,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1476,Z6442,Z1476,Z1476⟩,⟨(R Z2612 u118 118),Z7400,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3752⟩,⟨⟨(R u71 Z749 71),(R (R Z5552 u107 107) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z6758,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7614,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z4234⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5680 u100 100) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3206 126),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4614 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,(R Z5759 u107 107),Z1074,Z1074⟩,⟨Z2145,Z6867,Z2145,Z2145⟩,Z3351⟩,⟨⟨(R u7 Z305 7),(R Z5248 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6022,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2423,(R Z7135 u28 28),Z2423,Z2423⟩,Z3596⟩,⟨⟨(R u76 Z597 76),Z5467,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1558,Z6650,Z1558,Z1558⟩,⟨Z2664,Z7497,Z2664,Z2664⟩,Z3806⟩,⟨⟨(R u65 Z851 65),(R Z5590 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z6783 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2951 121),Z7703,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4667 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5789 u107 107) u112 112),Z1108,Z1108⟩,⟨(R Z2188 u110 110),Z6960,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3412⟩,⟨⟨(R u7 Z342 7),(R (R Z5278 u107 107) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z6206,Z1355,Z1355⟩,⟨(R u57 Z2525 57),Z7218,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3647⟩,⟨⟨(R u78 Z684 78),(R Z5492 u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u127 Z1597 127),Z6725,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u120 Z2703 120),Z7567,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3863⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5621 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6802,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3022 57),(R Z7750 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4407⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5821 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6990,Z2248,Z2248⟩,Z3470⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z5301,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1427,Z6374,Z1427,Z1427⟩,⟨Z2579,Z7270,Z2579,Z2579⟩,Z3712⟩,⟨⟨(R u7 Z719 7),(R (R Z5525 u100 100) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u128 128),Z6746,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7594 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3967⟩,⟨⟨Z969,(R Z5664 u100 100),Z969,Z969⟩,⟨(R Z1894 u38 38),Z6822,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3117,Z7814,Z3117,Z3117⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5226 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5939,Z1182,Z1182⟩,⟨Z2320,Z7100,Z2320,Z2320⟩,Z3550⟩,⟨⟨(R u76 Z581 76),(R Z5434 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1487,Z6486,Z1487,Z1487⟩,⟨Z2623,Z7414,Z2623,Z2623⟩,Z3759⟩,⟨⟨Z778,(R Z5557 u107 107),Z778,Z778⟩,⟨(R u65 Z1703 65),Z6763,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7622,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,Z4239⟩,⟨⟨Z1036,(R Z5685 u100 100),Z1036,Z1036⟩,⟨(R u7 Z1996 7),(R Z6845 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3257 127),Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4628,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5764,Z1079,Z1079⟩,⟨Z2154,Z6878,Z2154,Z2154⟩,Z3359⟩,⟨⟨(R u7 Z317 7),(R Z5252 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z6046,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2461,Z7152,Z2461,Z2461⟩,Z3615⟩,⟨⟨Z625,(R Z5473 u107 107),Z625,Z625⟩,⟨Z1580,Z6713,Z1580,Z1580⟩,⟨Z2669,Z7514,Z2669,Z2669⟩,Z3830⟩,⟨⟨Z859,(R Z5594 u100 100),Z859,Z859⟩,⟨Z1770,Z6787,Z1770,Z1770⟩,⟨(R u121 Z2956 121),Z7710,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4676,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R Z5794 u107 107),Z1116,Z1116⟩,⟨Z2198,Z6964,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R u1 Z402 1),(R Z5283 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),Z6246,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2542 121),Z7225,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩,⟨⟨(R u78 Z695 78),Z5499,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1614,Z6730,Z1614,Z1614⟩,⟨Z2725,Z7577,Z2725,Z2725⟩,Z3873⟩,⟨⟨(R u20 Z918 20),Z5630,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1822,(R Z6808 u28 28),Z1822,Z1822⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7757 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5209,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5828,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z7020,Z2256,Z2256⟩,Z3505⟩,⟨⟨(R Z514 u12 12),Z5418,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,Z6394,Z1447,Z1447⟩,⟨(R Z2585 u58 58),Z7277,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3719⟩,⟨⟨(R u71 Z733 71),(R Z5530 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z6750,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2790 62),Z7599,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u20 Z976 20),(R Z5668 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1905 102),Z6830,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3121,Z7828,Z3121,Z3121⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5230,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),Z5970,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7107,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u76 Z585 76),Z5438,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1498 u125 125),(R Z6554 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2632,Z7421,Z2632,Z2632⟩,Z3764⟩,⟨⟨(R u78 Z787 78),Z5564,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1726,Z6768,Z1726,Z1726⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7633 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4248⟩,⟨⟨Z1046,(R (R Z5691 u100 100) u112 112),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z6849,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4583,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,(R Z5700 u100 100),Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z6856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z5238 u107 107),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u120 Z1212 120),(R Z5990 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),Z7121,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨(R u76 Z590 76),(R (R Z5447 u100 100) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1541 126),Z6602,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2639,Z7461,Z2639,Z2639⟩,Z3783⟩,⟨⟨(R u1 Z819 1),Z5573,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1737 u38 38),Z6773,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2942 57),Z7665,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4650 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R Z5772 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2164,Z6899,Z2164,Z2164⟩,Z3380⟩,⟨⟨(R u71 Z330 71),Z5269,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1282 u90 90),Z6094,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7172,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3632⟩,⟨⟨Z641,(R Z5479 u107 107),Z641,Z641⟩,⟨(R u127 Z1586 127),Z6718,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2680,(R Z7524 u28 28),Z2680,Z2680⟩,Z3841⟩,⟨⟨(R u20 Z877 20),Z5612,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1787,Z6793,Z1787,Z1787⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7734 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),(R Z5802 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2212,(R Z6972 u28 28),Z2212,Z2212⟩,Z3441⟩,⟨⟨Z440,Z5290,Z440,Z440⟩,⟨Z1374,Z6342,Z1374,Z1374⟩,⟨(R u121 Z2551 121),Z7246,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5512 u107 107),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1640,Z6737,Z1640,Z1640⟩,⟨Z2744,Z7584,Z2744,Z2744⟩,Z3878⟩,⟨⟨Z928,Z5638,Z928,Z928⟩,⟨Z1833,Z6814,Z1833,Z1833⟩,⟨(R u121 Z3059 121),Z7769,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4452⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5215 u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1165 71),(R Z5841 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z7051,Z2295,Z2295⟩,Z3521⟩,⟨⟨(R u76 Z525 76),(R Z5424 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1472 u30 30),Z6422,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2607 u118 118),Z7375,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3737⟩,⟨⟨(R u71 Z745 71),Z5546,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z6755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2852 120),Z7608,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4224⟩,⟨⟨(R u20 Z986 20),(R (R Z5675 u100 100) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1957 102),Z6837,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u62 Z3182 62),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4599 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R Z5755 u107 107),Z1070,Z1070⟩,⟨(R Z2131 u107 107),Z6863,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3337⟩,⟨⟨(R u102 Z292 102),Z5242,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,Z6014,Z1235,Z1235⟩,⟨Z2403,(R Z7129 u28 28),Z2403,Z2403⟩,Z3593⟩,⟨⟨(R u76 Z594 76),(R Z5464 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1554,Z6626,Z1554,Z1554⟩,⟨Z2661,Z7490,Z2661,Z2661⟩,Z3801⟩,⟨⟨(R u65 Z845 65),Z5582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1755 102),Z6780,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2947 57),(R Z7693 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4351⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4655 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z5779,Z1104,Z1104⟩,⟨(R Z2185 u110 110),Z6948,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3386⟩,⟨⟨(R u7 Z337 7),Z5273,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6162,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7213,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u78 Z680 78),Z5486,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u127 Z1592 127),Z6722,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u120 Z2693 120),Z7548,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3860⟩,⟨⟨Z897,(R (R Z5618 u107 107) u112 112),Z897,Z897⟩,⟨Z1791,Z6798,Z1791,Z1791⟩,⟨Z3018,(R Z7744 u28 28),Z3018,Z3018⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5817 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,Z6984,Z2244,Z2244⟩,Z3449⟩,⟨⟨(R u76 Z470 76),(R Z5296 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,(R Z6363 u28 28),Z1392,Z1392⟩,⟨Z2570,(R Z7253 u28 28),Z2570,Z2570⟩,Z3707⟩,⟨⟨(R u7 Z713 7),(R Z5522 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z6742,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7590 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z966 u84 84),Z5645,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1843 u40 40),Z6818,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7799,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5220,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5855,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2316,(R Z7097 u28 28),Z2316,Z2316⟩,Z3530⟩,⟨⟨(R u76 Z577 76),Z5429,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1481,Z6446,Z1481,Z1481⟩,⟨Z2613,Z7409,Z2613,Z2613⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R Z5553 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z6760,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7616,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z4235⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5681 u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4615 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R Z5761 u112 112),Z1075,Z1075⟩,⟨Z2147,Z6868,Z2147,Z2147⟩,Z3352⟩,⟨⟨(R u7 Z306 7),(R (R Z5249 u100 100) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6026,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2427 u63 63),(R Z7136 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3608⟩,⟨⟨Z599,Z5468,Z599,Z599⟩,⟨Z1559,Z6666,Z1559,Z1559⟩,⟨Z2665,Z7499,Z2665,Z2665⟩,Z3820⟩,⟨⟨(R u65 Z853 65),(R (R Z5591 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),Z6784,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2952 121),Z7705,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4668 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R Z5790 u107 107),Z1110,Z1110⟩,⟨Z2191,(R Z6961 u28 28),Z2191,Z2191⟩,Z3413⟩,⟨⟨(R u1 Z389 1),(R Z5279 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z6218,Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z7219,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u78 Z686 78),Z5494,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u127 Z1598 127),Z6727,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7568 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3864⟩,⟨⟨(R Z913 u84 84),(R Z5625 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6804,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z3032 57),(R Z7751 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),Z5823,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R Z6999 u28 28),Z2250,Z2250⟩,Z3471⟩,⟨⟨(R u76 Z481 76),Z5303,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),Z6378,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2581 u58 58),Z7272,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3713⟩,⟨⟨(R u7 Z722 7),(R Z5526 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1658 u128 128),Z6747,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2771 u125 125),(R Z7595 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4199⟩,⟨⟨(R u20 Z971 20),(R (R Z5665 u100 100) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1897,Z6823,Z1897,Z1897⟩,⟨(R Z3118 u128 128),Z7815,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1183 20),Z5954,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2332,Z7101,Z2332,Z2332⟩,Z3563⟩,⟨⟨(R u76 Z582 76),Z5435,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1495 u125 125),Z6506,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2625,Z7415,Z2625,Z2625⟩,Z3760⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5559 u112 112),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1704 65),Z6764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2911 120),Z7627,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4240⟩,⟨⟨Z1038,(R (R Z5687 u100 100) u112 112),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z6846 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4631,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨(R Z2157 u58 58),Z6879,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z5253 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z6062 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7154,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3616⟩,⟨⟨(R u78 Z628 78),(R (R Z5474 u107 107) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1581,Z6714,Z1581,Z1581⟩,⟨(R u20 Z2670 20),Z7515,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3833⟩,⟨⟨Z864,(R Z5608 u107 107),Z864,Z864⟩,⟨Z1771,Z6789,Z1771,Z1771⟩,⟨(R u121 Z2957 121),Z7711,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5796 u107 107) u112 112),Z1119,Z1119⟩,⟨Z2204,Z6965,Z2204,Z2204⟩,Z3424⟩,⟨⟨(R u65 Z424 65),(R Z5285 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z6262,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2544 121),Z7231,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3656⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5501,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6731,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2731,(R Z7578 u28 28),Z2731,Z2731⟩,Z3874⟩,⟨⟨(R u20 Z919 20),(R Z5632 u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1826,Z6809,Z1826,Z1826⟩,⟨(R u121 Z3046 121),(R Z7764 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5210 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z7025,Z2259,Z2259⟩,Z3509⟩,⟨⟨(R Z515 u12 12),(R Z5419 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,Z6398,Z1461,Z1461⟩,⟨(R Z2586 u58 58),Z7288,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3722⟩,⟨⟨(R u71 Z736 71),(R Z5542 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1669 1),Z6751,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2825,Z7603,Z2825,Z2825⟩,Z4215⟩,⟨⟨(R u20 Z977 20),(R Z5670 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1914,Z6831,Z1914,Z1914⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7830,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨Z247,Z5231,Z247,Z247⟩,⟨(R u20 Z1194 20),Z5971,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7108 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3569⟩,⟨⟨(R u76 Z586 76),Z5439,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1499 u125 125),(R Z6562 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2634,Z7436,Z2634,Z2634⟩,Z3775⟩,⟨⟨(R u76 Z790 76),(R Z5566 u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1727,(R Z6769 u28 28),Z1727,Z1727⟩,⟨(R u57 Z2938 57),Z7634,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4315⟩,⟨⟨Z1050,(R Z5693 u100 100),Z1050,Z1050⟩,⟨(R u57 Z2095 57),Z6850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317,Z4570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26093 ok26093)
