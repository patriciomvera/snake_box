import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s24744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349911810059) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 981894682009731124) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 7453178237092054122508) (lf 1646665) (lf 1646665)) (lf 131407411994831)) (node (node (lf 1155211) (lf 963880277192015883) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 9371999931821271629878) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 111063962566726) (lf 14966972619) (lf 14966972619)) (lf 9372063017957162926262)) (node (node (lf 12013756563) (lf 900814493943660588) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9371972927815693402198) (lf 1499191) (lf 1499191)) (lf 2040025) (lf 3162407)) (node (node (lf 4228112407) (lf 1080990364876013670) (lf 4228112407) (lf 4228112407)) (node (lf 17114325151) (lf 16442900502) (lf 17114325151) (lf 17114325151)) (lf 1099004218327990436) (lf 3424615))) (node (node (node (lf 1204363) (lf 963869285364187188) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1117012566435889204) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013063) (lf 87970996813846) (lf 119311039013063) (lf 119311039013063)) (lf 1657386792661942320)) (node (node (lf 253969) (lf 1026938369496236043) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 1080983770222166080) (lf 62126769446959) (lf 62126769446959)) (lf 16174948553) (lf 1720444884563640382)) (node (node (lf 10256777044239291965446) (lf 1116991674104348724) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 1053968771272491110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14967038159) (lf 3178801)) (node (node (lf 158333969637406) (lf 8633895976193365557292) (lf 158333969637406) (lf 158333969637406)) (node (lf 869299194036617376) (lf 1103500669115629636) (lf 869299194036617376) (lf 869299194036617376)) (lf 61030076801067) (lf 3424627))) (node (node (node (lf 9463472261) (lf 900819990360948790) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 8412580088802280210486) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314768067) (lf 93469494558756) (lf 129207314768067) (lf 129207314768067)) (lf 2007219)) (node (node (lf 1695903) (lf 131956026171504) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8855401035659521736776) (lf 106114751766673) (lf 106114751766673)) (lf 680005) (lf 3449251)) (node (node (lf 14563844233) (lf 1035933477881299008) (lf 14563844233) (lf 14563844233)) (node (lf 16711622837) (lf 9150666049822886068324) (lf 16711622837) (lf 16711622837)) (lf 14564335777) (lf 3408193)) (node (node (lf 12953329809) (lf 1026940573351444524) (lf 12953329809) (lf 12953329809)) (node (lf 6778560579) (lf 7453178234893030866952) (lf 6778560579) (lf 6778560579)) (lf 1941739) (lf 3473791))) (node (node (node (lf 1368199) (lf 119859653435456) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 9371909859828724056118) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 13154844740) (lf 1695823) (lf 1695823)) (lf 8523800679)) (node (node (lf 11879456905) (lf 1144039658134208523) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 9150620998433449492552) (lf 1499315) (lf 1499315)) (lf 9076798002144061571222) (lf 3244303)) (node (node (lf 14698143899) (lf 1053959971018719318) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 1103486371437723656) (lf 69823350956063) (lf 69823350956063)) (lf 15369789635) (lf 3391829)) (node (node (lf 55528894341157) (lf 7379517383576880857140) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 891813890416492552) (lf 56630687899719) (lf 56630687899719)) (lf 69826572574799) (lf 105563585773579)))) (node (node (node (node (lf 548883) (lf 900814492534374444) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 9150485879449511854132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 90169349013516) (lf 48933703852103) (lf 48933703852103)) (lf 140203773452495)) (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 981894682815037504) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 122059079008326) (lf 16040845519) (lf 16040845519)) (lf 206716307161176)) (node (node (lf 10537312403) (lf 1053936881274535980) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 9371981935014948159574) (lf 65424633159703) (lf 65424633159703)) (lf 122060489244826) (lf 3309863)) (node (node (lf 10805829783) (lf 1117024659453182064) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1103500666968145956) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 3441003))) (node (node (node (lf 1597587) (lf 119858848161844) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 8855464075059188760628) (lf 11879620745) (lf 11879620745)) (node (lf 972891882211819656) (lf 118757322850326) (lf 972891882211819656) (lf 972891882211819656)) (lf 132507124990160)) (node (node (lf 1187979) (lf 1080981567642140758) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 8855464081656258527296) (lf 62126769446929) (lf 62126769446929)) (lf 16174948553) (lf 140203773386943)) (node (node (lf 14429905047) (lf 963870386285101110) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 1080992568060018794) (lf 12416639157) (lf 12416639157)) (lf 17114587295) (lf 3375413)) (node (node (lf 10805829789) (lf 981890283426283564) (lf 10805829789) (lf 10805829789)) (node (lf 5570650179) (lf 16443326538) (lf 5570650179) (lf 5570650179)) (lf 1630363545428901930) (lf 3424633))) (node (node (node (lf 11074117765) (lf 119858982379574) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 8412616117599299239990) (lf 15772000427) (lf 15772000427)) (node (lf 14027415693) (lf 12349390886) (lf 14027415693) (lf 14027415693)) (lf 1859795)) (node (node (lf 2214731789) (lf 136354072682616) (lf 2214731789) (lf 2214731789)) (node (lf 16174817457) (lf 1035947774485250120) (lf 16174817457) (lf 16174817457)) (lf 5973254165) (lf 3178761)) (node (node (lf 14564139169) (lf 1144019868938387520) (lf 14564139169) (lf 14564139169)) (node (lf 12819259547) (lf 9150666050922397696102) (lf 12819259547) (lf 12819259547)) (lf 14899871904) (lf 3547567)) (node (node (lf 2886000675) (lf 1117012565899018284) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 90169080578056) (lf 13490495683) (lf 13490495683)) (lf 16175177901) (lf 94568469331979))) (node (node (node (lf 9740205138888510980100) (lf 1035933474257108999) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 1080983769551077430) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 13289062470) (lf 7449747535) (lf 7449747535)) (lf 7986798647)) (node (node (lf 14027202705) (lf 1144040757645852683) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 9371999941716876279880) (lf 1466515) (lf 1466515)) (lf 1777753) (lf 3162391)) (node (node (lf 88521223397517) (lf 125358956576868) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 1103500665089097736) (lf 12953575599) (lf 12953575599)) (lf 15504007331) (lf 3277151)) (node (node (lf 12148056227) (lf 8486322028001467220020) (lf 12148056227) (lf 12148056227)) (node (lf 118210990497987) (lf 104462731952136) (lf 118210990497987) (lf 118210990497987)) (lf 69826438324303) (lf 14631010311)))) (node (node (node (node (lf 1138821) (lf 119858311290924) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 8634040095779488186420) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 12349177868) (lf 48933166948361) (lf 48933166948361)) (lf 8855513644349823500462)) (node (node (lf 9731940485) (lf 1080973870792310856) (lf 9731940485) (lf 9731940485)) (node (lf 11745452199) (lf 8855337980866691924032) (lf 11745452199) (lf 11745452199)) (node (lf 1513254010252492816) (lf 8781623070961850581072) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1121531563521802424)) (node (node (lf 12147990677) (lf 819754098697355316) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091751) (lf 9150666042126304673878) (lf 105015777091751) (lf 105015777091751)) (lf 69825364418639) (lf 3244331)) (node (node (lf 12819095707) (lf 981883686356418604) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 1103490772168654896) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143297191) (lf 3375473))) (node (node (node (lf 1409359877) (lf 1053941275965161479) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 8855491096656953032756) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328513094792527882) (lf 91270202834976) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132506990543024)) (node (node (lf 1695889) (lf 125358956118027) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 9371981922920320254016) (lf 106114751783085) (lf 106114751783085)) (lf 1728595) (lf 140203706269886)) (node (node (lf 12416376981) (lf 1053942378832674870) (lf 12416376981) (lf 12416376981)) (node (lf 1515703) (lf 1144046261378203760) (lf 1515703) (lf 1515703)) (lf 140202699612367) (lf 3522869)) (node (node (lf 12953329821) (lf 981894681472860204) (lf 12953329821) (lf 12953329821)) (node (lf 15235326147) (lf 16443621486) (lf 15235326147) (lf 15235326147)) (lf 131407411765419) (lf 3539321))) (node (node (node (lf 13221798021) (lf 1053942375476805639) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 9150485880549023481910) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027366541) (lf 107763548586026) (lf 14027366541) (lf 14027366541)) (lf 2040053)) (node (node (lf 5435957257) (lf 139652607565950) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1144034165542338632) (lf 1466419) (lf 1466419)) (lf 52232775720983) (lf 3293449)) (node (node (lf 972878685320429704) (lf 1035937875927810120) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12752142490) (lf 9372063010803357253738) (lf 12752142490) (lf 12752142490)) (lf 7181475939) (lf 3342663)) (node (node (lf 15235063971) (lf 9371972904725949218860) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 91268592222216) (lf 13490495621) (lf 13490495621)) (lf 1957999) (lf 98966515908619))) (node (node (node (lf 1187977) (lf 1080969472745799744) (lf 1187977) (lf 1187977)) (node (lf 1062946280693907596) (lf 8855464076158700388406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 14497022040) (lf 6375989319) (lf 6375989319)) (lf 16712130775)) (node (node (lf 5570224147) (lf 1117021359777448042) (lf 5570224147) (lf 5570224147)) (node (lf 1387137825643986964) (lf 1026940576170016854) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8120901705) (lf 3293463)) (node (node (lf 87971467575444) (lf 136354072854648) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691372703) (lf 16442818572) (lf 106115691372703) (lf 106115691372703)) (lf 1876069) (lf 3375461)) (node (node (lf 11611185285) (lf 7379562419573154644020) (lf 11611185285) (lf 11611185285)) (node (lf 127008023060679) (lf 7674737322161552801800) (lf 127008023060679) (lf 127008023060679)) (lf 132507192090831) (lf 125354795368459)))) (node (node (node (node (lf 1138823) (lf 1116987273641295883) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1026940573888315444) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095304) (lf 108861583835156) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1974385)) (node (node (lf 10537246853) (lf 1144024265575612488) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 9371909865326282195008) (lf 16040452263) (lf 16040452263)) (lf 14027448521) (lf 1999084)) (node (node (lf 1237015) (lf 1026919681556774964) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1053967671760863332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967070935) (lf 3391789)) (node (node (lf 14966841503) (lf 7379517379178834346028) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 134704671424600) (lf 106115288670369) (lf 106115288670369)) (lf 1108012517094375590) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1116991671687872523) (lf 2483134469) (lf 2483134469)) (node (lf 101166882259080) (lf 9372026952319524274228) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698504387) (lf 12349341728) (lf 14698504387) (lf 14698504387)) (lf 1666396739890462770)) (node (node (lf 1302663) (lf 126458468065382) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 981902379933417544) (lf 132504104607919) (lf 132504104607919)) (lf 14430134419) (lf 3195139)) (node (node (lf 14564139159) (lf 900825489059938368) (lf 14564139159) (lf 14564139159)) (node (lf 12953526453) (lf 9371981942711529554020) (lf 12953526453) (lf 12953526453)) (lf 9371950412022486253726) (lf 3522871)) (node (node (lf 12953329821) (lf 9150485875051465343020) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 8190984947447971807240) (lf 14161633475) (lf 14161633475)) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 319495) (lf 1116992771199516683) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8486466144289054965814) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766885004) (lf 108863462883376) (lf 114362766885004) (lf 114362766885004)) (lf 8523817079)) (node (node (lf 9731940489) (lf 1080989262411497483) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 9150611991234194735176) (lf 12282405043) (lf 12282405043)) (lf 122610110881991) (lf 3244301)) (node (node (lf 120407194837147) (lf 1144024266984898632) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1103472077786349576) (lf 1564735) (lf 1564735)) (lf 7181459523) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 9150638997438796218412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 7231916385199915925512) (lf 1630279) (lf 1630279)) (lf 62129856929839) (lf 100066027552779))) (node (node (node (lf 106507) (lf 1144019867529101376) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 9150620988537844842550) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 114362363281476) (lf 14027448519) (lf 14027448519)) (lf 17114783927)) (node (node (lf 14161191059) (lf 1144050653250650123) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 1117012568717590614) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 136903762043081) (lf 3244321)) (node (node (lf 2214846487) (lf 1080989265364385892) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 1103486372243030036) (lf 12819292335) (lf 12819292335)) (lf 1603336999258325028) (lf 3506533)) (node (node (lf 15369281669) (lf 8633941016587685855284) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 118756383326216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192058031) (lf 128653330571370))))) (node (node (node (node (node (lf 286725) (lf 810742494416699403) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 8412616116499787612212) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453701) (lf 6493974566855176880140) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994799)) (node (node (lf 1269899) (lf 119860190306376) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 9150666024534118629430) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 114362497499206) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 14161240211) (lf 119858311430188) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 8634112172065223917654) (lf 34638307680295) (lf 34638307680295)) (lf 122610245066907) (lf 3211559)) (node (node (lf 6375596055) (lf 1117019161895043174) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 16442982432) (lf 140200551833775) (lf 140200551833775)) (lf 9003074083391570215076) (lf 3457383))) (node (node (node (lf 1335435) (lf 119858847449095) (lf 1335435) (lf 1335435)) (node (lf 12416589991) (lf 1144034164200161332) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211819716) (lf 12349259798) (lf 972891882211819716) (lf 972891882211819716)) (lf 202317723467824)) (node (node (lf 647185) (lf 1035945568885194763) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 1117012567241195584) (lf 35737416605713) (lf 35737416605713)) (lf 1974481) (lf 1720444884563509310)) (node (node (lf 12282159251) (lf 1144013271868620852) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1080990369036763238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587351) (lf 3211569)) (node (node (lf 158333969637392) (lf 9371765739143089799212) (lf 158333969637392) (lf 158333969637392)) (node (lf 106115221553312) (lf 16443277380) (lf 106115221553312) (lf 106115221553312)) (lf 61030076604459) (lf 3252619))) (node (node (node (lf 11074084997) (lf 963870384875814966) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 8633941017687197483062) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478159274122) (lf 96768029491236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023651)) (node (node (lf 1695919) (lf 131956025982987) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 9150548940839411433544) (lf 132504104607917) (lf 132504104607917)) (lf 679957) (lf 3482023)) (node (node (lf 14564139157) (lf 1053947876390813760) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 9372026978707803340900) (lf 1581241) (lf 1581241)) (lf 14899937488) (lf 3440961)) (node (node (lf 1335331) (lf 1035947772606201900) (lf 1335331) (lf 1335331)) (node (lf 6778593349) (lf 7453205256490795139080) (lf 6778593349) (lf 6778593349)) (lf 15906726061) (lf 3539327))) (node (node (node (lf 1630343) (lf 119859652853771) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 1026940574022533174) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 936857586492899398) (lf 5436465227) (lf 5436465227)) (lf 8523800663)) (node (node (lf 14026940553) (lf 1053968763756265483) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 9371981927318366765128) (lf 12282388643) (lf 12282388643)) (lf 9076770979996205891734) (lf 3260687)) (node (node (lf 14698111123) (lf 1080981568782991446) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672799) (lf 1103489669972656136) (lf 69823216672799) (lf 69823216672799)) (lf 15369789603) (lf 3473749)) (node (node (lf 55528894275589) (lf 7896026217641687826484) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 936849886690279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 69826572574767) (lf 105563586388032)))) (node (node (node (node (lf 548899) (lf 119858310512647) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 9371846808334429126708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 93467883945996) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452463)) (node (node (lf 9887652990688889487364) (lf 1035937874518523976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 8412616123096857378880) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 130855172161606) (lf 1712209) (lf 1712209)) (lf 25233924184)) (node (node (lf 12147925139) (lf 1080958479038808108) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578662) (lf 8855491115348650704982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122060489179290) (lf 3326247)) (node (node (lf 12819112095) (lf 1144046257217454192) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 16443015204) (lf 35738356162593) (lf 35738356162593)) (lf 13208400242012121219142) (lf 3457387))) (node (node (node (lf 1597603) (lf 1026919680147488820) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 9150611980239078457396) (lf 12416491657) (lf 12416491657)) (node (lf 972891882211803272) (lf 122055857782806) (lf 972891882211803272) (lf 972891882211803272)) (lf 132507124990128)) (node (node (lf 1187975) (lf 1117010364392734806) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 9150611986836148224064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14027399313) (lf 140204243271902)) (node (node (lf 118209782145171) (lf 119858982518838) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1117021365079048298) (lf 12953526455) (lf 12953526455)) (lf 122610245099727) (lf 3391797)) (node (node (lf 12953329823) (lf 8633941012189639344172) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 16443375696) (lf 13356277955) (lf 13356277955)) (lf 1630361895557480490) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1026920777309929483) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 8486403093894271664182) (lf 11745452195) (lf 11745452195)) (node (lf 13624713357) (lf 108862791794726) (lf 13624713357) (lf 13624713357)) (lf 1859763)) (node (node (lf 3288473613) (lf 136354072559627) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 1053962172994764872) (lf 16174686353) (lf 16174686353)) (lf 565269) (lf 3211529)) (node (node (lf 14564139145) (lf 963880281889751112) (lf 14564139145) (lf 14564139145)) (node (lf 12819194011) (lf 9372063008604333998182) (lf 12819194011) (lf 12819194011)) (lf 14497218720) (lf 3162439)) (node (node (lf 11208532131) (lf 1144034163663290412) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 6494001586253917896712) (lf 125907571876035) (lf 125907571876035)) (lf 1941733) (lf 94568470110252))) (node (node (node (lf 9740205138888510980100) (lf 1035933476472012864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1117012566570106934) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 13557497930) (lf 5302214727) (lf 5302214727)) (lf 7986667575)) (node (node (lf 1543675923) (lf 1080992560946429963) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 9150666034429723279432) (lf 1482805) (lf 1482805)) (lf 5973401673) (lf 3211543)) (node (node (lf 86322065875085) (lf 126458468204646) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 1103503963624030216) (lf 12953575583) (lf 12953575583)) (lf 15772442819) (lf 3318163)) (node (node (lf 15369281699) (lf 8633895980591412068404) (lf 15369281699) (lf 15369281699)) (node (lf 127007083520195) (lf 7453367386077380771848) (lf 127007083520195) (lf 127007083520195)) (lf 69826438324271) (lf 14631010315)))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8855401024664405458996) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 122055186694156) (lf 48933703852041) (lf 48933703852041)) (lf 9372026984762365821102)) (node (node (lf 95118293082253) (lf 1080973871060746312) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 9150485886046581620800) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540187664) (lf 122059750096976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1121531563521802424)) (node (node (lf 12147925125) (lf 864790094971142196) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 9372026971011221946454) (lf 101717107859607) (lf 101717107859607)) (lf 69825364418591) (lf 3260715)) (node (node (lf 14966579355) (lf 8412526040109193527340) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 1103496269726875696) (lf 175926222913568) (lf 175926222913568)) (lf 1108016365720846534) (lf 3408241))) (node (node (node (lf 2483101701) (lf 1053941277911760948) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 9150639001836842729524) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198019) (lf 96767761055776) (lf 13893198019) (lf 13893198019)) (lf 974947)) (node (node (lf 1302667) (lf 125358956437604) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 9150639008433912496192) (lf 132503030849709) (lf 132503030849709)) (lf 712787) (lf 1148553160883421374)) (node (node (lf 14563860629) (lf 1080963976596946998) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 1144050659424714872) (lf 16711622839) (lf 16711622839)) (lf 140202699612319) (lf 3359031)) (node (node (lf 1319069) (lf 8412616112101741101100) (lf 1319069) (lf 1319069)) (node (lf 13624729795) (lf 5903588682303826657288) (lf 13624729795) (lf 13624729795)) (lf 1071986469458690250) (lf 3187075))) (node (node (node (lf 1105927) (lf 1053942377423388726) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9371846809433940754486) (lf 1417261) (lf 1417261)) (node (lf 15906513037) (lf 108863060230186) (lf 15906513037) (lf 15906513037)) (lf 2007269)) (node (node (lf 3288604689) (lf 139652607598718) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8486529204579442917448) (lf 3691421747) (lf 3691421747)) (lf 52232641372183) (lf 3326217)) (node (node (lf 972878685320413320) (lf 1053952274437324872) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12752076954) (lf 9372063014101892137072) (lf 12752076954) (lf 12752076954)) (lf 6778806339) (lf 3457353)) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 6494019600652427411464) (lf 125907571875973) (lf 125907571875973)) (lf 62129856929895) (lf 98966516621364))) (node (node (node (lf 13490069641) (lf 1080969471201902603) (lf 13490069641) (lf 13490069641)) (node (lf 1062944631225090188) (lf 9150611981338590085174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 15973417070) (lf 7449731143) (lf 7449731143)) (lf 16712130743)) (node (node (lf 10134659219) (lf 1144042956669141003) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 1035947775424774230) (lf 169328347742228) (lf 169328347742228)) (lf 14564384969) (lf 3195163)) (node (node (lf 87971467575436) (lf 139652607737982) (lf 87971467575436) (lf 87971467575436)) (node (lf 140200686117047) (lf 1103464382010146836) (lf 140200686117047) (lf 140200686117047)) (lf 195719848542276) (lf 3391845)) (node (node (lf 15369347237) (lf 7896071253637961613364) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 108860778528776) (lf 127008023044291) (lf 127008023044291)) (lf 132507192090799) (lf 126454307283046)))) (node (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1035947773143072820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039078920) (lf 114359142055956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 62129856716849)) (node (node (lf 11610988677) (lf 1144024264971190283) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 1026940574693621824) (lf 16040583343) (lf 16040583343)) (lf 132505178595529) (lf 2089087)) (node (node (lf 47832447049751) (lf 1035926880811532340) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 1080989269525135460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967070927) (lf 3440941)) (node (node (lf 1318945) (lf 7896026213243641315372) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 2007224) (lf 106115624272048) (lf 106115624272048)) (lf 1108016365720617126) (lf 3539313))) (node (node (node (lf 2483200005) (lf 1116991672963498036) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 9372062981116543303732) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 107762877497376) (lf 15772246211) (lf 15772246211)) (lf 2023669)) (node (node (lf 1433735) (lf 128657491050507) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 8412679177889687191624) (lf 12953460909) (lf 12953460909)) (lf 14698569923) (lf 3227907)) (node (node (lf 12416458901) (lf 963875883843240000) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184565) (lf 8855491123045232099428) (lf 136902151184565) (lf 136902151184565)) (lf 14967054545) (lf 3277119)) (node (node (lf 12953329809) (lf 9371846803936382615596) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 76974940848136) (lf 15235375299) (lf 15235375299)) (lf 1071985919098699946) (lf 3383707))) (node (node (node (lf 581639) (lf 1144014369366392843) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 8634040096878999814198) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376204) (lf 8781623053369664536624) (lf 129756332376204) (lf 129756332376204)) (lf 8121147495)) (node (node (lf 10805715085) (lf 1117018059967332363) (lf 10805715085) (lf 10805715085)) (node (lf 1482931) (lf 9371972920119112007752) (lf 1482931) (lf 1482931)) (lf 119311441649815) (lf 3293453)) (node (node (lf 10537361555) (lf 119861130002518) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 1103473177297993736) (lf 35738356211759) (lf 35738356211759)) (lf 7181459491) (lf 3178833)) (node (node (lf 1351717) (lf 9371999926323713490988) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 7453277314084833198088) (lf 47833655337027) (lf 47833655337027)) (lf 69826572574823) (lf 100066028249142))) (node (node (node (lf 221195) (lf 1144019866924613643) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9371981917422762115126) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 118760409858116) (lf 14966989007) (lf 14966989007)) (lf 16577781975)) (node (node (lf 10403111059) (lf 810742501396086828) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1144034166481862742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14564384969) (lf 3277089)) (node (node (lf 4228128799) (lf 1117018062383415396) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 1103496267847827476) (lf 12819292319) (lf 12819292319)) (lf 195719848296484) (lf 3539301)) (node (node (lf 99517413499013) (lf 9150449850652492824628) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 130851011411976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735759) (lf 131951865233419))))) (node (node (node (node (node (lf 548869) (lf 819749693805658123) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 8633977045384704884788) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 8191075021639542636556) (lf 48933166964805) (lf 48933166964805)) (lf 140203773485263)) (node (node (lf 1400971) (lf 119860189790219) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 9372026953419035902006) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 118760544075846) (lf 14966972615) (lf 14966972615)) (lf 206716307161176)) (node (node (lf 1220629) (lf 1026915283510263852) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 8855473100950141190230) (lf 30239992635415) (lf 30239992635415)) (lf 122610245001371) (lf 3227943)) (node (node (lf 6375858207) (lf 1117021360918298730) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 1103489671851704356) (lf 140200551833759) (lf 140200551833759)) (lf 1099008066820014244) (lf 3359083))) (node (node (node (lf 1597579) (lf 119858848129076) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 8486529193584326639668) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 108861718052886) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507191877809)) (node (node (lf 385055) (lf 1035945571368353878) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 1144034165005467712) (lf 62126769446957) (lf 62126769446957)) (lf 1712273) (lf 140204310388927)) (node (node (lf 14429642899) (lf 864791194482769974) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719541) (lf 1117019166055792742) (lf 106115288719541) (lf 106115288719541)) (lf 14967038111) (lf 3244337)) (node (node (lf 10805829789) (lf 7379562415175108132908) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 1103500669249847366) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098570) (lf 3375481))) (node (node (node (lf 13221568645) (lf 119858982346806) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 7896107283534492270646) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027415749) (lf 12349374500) (lf 14027415749) (lf 14027415749)) (lf 2023635)) (node (node (lf 7600842271574581133446) (lf 131956026204272) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 9371909869724328706120) (lf 132503030833297) (lf 132503030833297)) (lf 729157) (lf 3547567)) (node (node (lf 12416458889) (lf 1080969474155085888) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 9372063007504822370404) (lf 16711688377) (lf 16711688377)) (lf 122060287901856) (lf 3473729)) (node (node (lf 2617548835) (lf 1053962171115716652) (lf 2617548835) (lf 2617548835)) (node (lf 4899512325) (lf 8191075019440519381000) (lf 4899512325) (lf 4899512325)) (lf 16175177957) (lf 126452897726475))) (node (node (node (lf 1122313) (lf 119859653468224) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 1035947773277290550) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 972886383511928902) (lf 5436465223) (lf 5436465223)) (lf 8523800631)) (node (node (lf 11879587985) (lf 1080990361923141643) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 8855491107652069310536) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061472918) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 1117010365802020950) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 1103490769484300296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15772475619) (lf 3490133)) (node (node (lf 10773348923200854310916) (lf 981884786404933684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 972878683709308936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324327) (lf 109961632866376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858311258156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 981902378591240244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 96766418878476) (lf 48933166964745) (lf 48933166964745)) (lf 9372026984762366017742)) (node (node (lf 1206973497100812292) (lf 1035937872303685643) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819243183) (lf 8486403099391829803072) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 8781623067663315697738) (lf 62127843434569) (lf 62127843434569)) (lf 136905708437720)) (node (node (lf 99516339626131) (lf 1116987276057837612) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 9150639020528540401750) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 120410617757850) (lf 3162411)) (node (node (lf 14966595743) (lf 1144050655263965304) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 16443031590) (lf 175926223028272) (lf 175926223028272)) (lf 13208400242012121219110) (lf 3539307))) (node (node (node (lf 7158066364012550996100) (lf 1026919680415924276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 9371972909123995729972) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 130851950936086) (lf 1663051) (lf 1663051)) (lf 1085498367919390896)) (node (node (lf 1302673) (lf 1144031961552699403) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 9371972915721065496640) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 132505178546321) (lf 140204243271870)) (node (node (lf 7896026205551422750854) (lf 1026920781068402742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 1144042962843320426) (lf 12953526455) (lf 12953526455)) (lf 140202699612375) (lf 3424565)) (node (node (lf 1319071) (lf 9371810775139363586092) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 16443441240) (lf 13624713411) (lf 13624713411)) (lf 13355938164155175485482) (lf 3473785))) (node (node (node (lf 11074183301) (lf 1026920779927552054) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715875) (lf 8633977046484216512566) (lf 129204361715875) (lf 129204361715875)) (node (lf 15906463885) (lf 96768432144426) (lf 15906463885) (lf 15906463885)) (lf 1728691)) (node (node (lf 2214731785) (lf 136354072715384) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 1080983770759037000) (lf 132504104607889) (lf 132504104607889)) (lf 1531272257321074708) (lf 3227913)) (node (node (lf 828750302433935496) (lf 119860190478408) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12013887643) (lf 9150666053121420951658) (lf 12013887643) (lf 12013887643)) (lf 1859683) (lf 3227975)) (node (node (lf 11476967587) (lf 8486529189186280128556) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 7231871349203642138632) (lf 15369543875) (lf 15369543875)) (lf 15906676909) (lf 98966515908615))) (node (node (node (lf 1188989885118226438) (lf 1035933474257109003) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390243469) (lf 1144034164334379062) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 972891881070067792) (lf 6375989323) (lf 6375989323)) (lf 17114800375)) (node (node (lf 5570207763) (lf 1117021358502264839) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856932) (lf 9372026963314640552008) (lf 169328347856932) (lf 169328347856932)) (lf 8120901719) (lf 3227927)) (node (node (lf 88521223348365) (lf 128657491460202) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114341567) (lf 16442785800) (lf 17114341567) (lf 17114341567)) (lf 15772442787) (lf 3342687)) (node (node (lf 125906229436579) (lf 9150404814656219037748) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393167559) (lf 8191237149027105013768) (lf 118211393167559) (lf 118211393167559)) (lf 132507192090855) (lf 14631010443)))) (node (node (node (node (lf 1335429) (lf 1035922479140667403) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9150548929844295155764) (lf 15503581351) (lf 15503581351)) (node (lf 12101460473106039095364) (lf 87970862596116) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9372026984762097385646)) (node (node (lf 10537279629) (lf 1117002667811340360) (lf 10537279629) (lf 10537279629)) (node (lf 16040452267) (lf 981902379396546624) (lf 16040452267) (lf 16040452267)) (node (lf 1712335) (lf 130855843250256) (lf 1712335) (lf 1712335)) (lf 136905573990584)) (node (node (lf 99516339626117) (lf 900818891990171700) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 9372062999808240975958) (lf 105015642841239) (lf 105015642841239)) (lf 1576312102153994270) (lf 3309867)) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 16443113520) (lf 106115691389105) (lf 106115691389105)) (lf 1108016365720846502) (lf 3441009))) (node (node (node (lf 4630585349) (lf 1053941275965161483) (lf 4630585349) (lf 4630585349)) (node (lf 101166211170440) (lf 9371999930721760002100) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698537163) (lf 936849888300892192) (lf 14698537163) (lf 14698537163)) (lf 974899)) (node (node (lf 1433739) (lf 126458468032614) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 9371999937318829768768) (lf 12953460911) (lf 12953460911)) (lf 14698602707) (lf 3162371)) (node (node (lf 12416458903) (lf 1116992773615976502) (lf 12416458903) (lf 12416458903)) (node (lf 16711622839) (lf 8634112179761805312100) (lf 16711622839) (lf 16711622839)) (lf 140202699579599) (lf 3408183)) (node (node (lf 106113677893777) (lf 8633977040986658373676) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 6124949611188743929864) (lf 14161600707) (lf 14161600707)) (lf 1071986469458690218) (lf 3219847))) (node (node (node (lf 73735) (lf 1053942375476805643) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 981902378725457974) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906414733) (lf 111062083518506) (lf 15906414733) (lf 15906414733)) (lf 2007221)) (node (node (lf 5436088337) (lf 1035953265466703883) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 8634103157169387765832) (lf 3557187619) (lf 3557187619)) (lf 103367511432038939215151174) (lf 3178765)) (node (node (lf 1270031589404983306) (lf 1080973872201597000) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11946770586) (lf 1103458883646619656) (lf 11946770586) (lf 11946770586)) (lf 6778806307) (lf 3490121)) (node (node (lf 12013887651) (lf 9150620983040286703660) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 7453250292487068925960) (lf 15369543813) (lf 15369543813)) (lf 69826572574827) (lf 100066027552775))) (node (node (node (lf 1646729) (lf 1116998269764829248) (lf 1646729) (lf 1646729)) (node (lf 1062946280693858444) (lf 9371972910223507357750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 108864805060676) (lf 7449862223) (lf 7449862223)) (lf 17114783975)) (node (node (lf 10403094675) (lf 1117024657037197323) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1053962173934288982) (lf 99517816152213) (lf 99517816152213)) (lf 16711885015) (lf 3178785)) (node (node (lf 86321998758028) (lf 1035953269090599012) (lf 86321998758028) (lf 86321998758028)) (node (lf 140200686117039) (lf 1103473178103300116) (lf 140200686117039) (lf 140200686117039)) (lf 195719848542244) (lf 3424613)) (node (node (lf 12148056197) (lf 981890283963154484) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 111059801817096) (lf 127008023109831) (lf 127008023109831)) (lf 140203907735783) (lf 126454307012619)))) (node (node (node (node (lf 1335431) (lf 864790088797028363) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 1053962171652587572) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614661) (lf 118757188632596) (lf 114912455614661) (lf 114912455614661)) (lf 202317723713616)) (node (node (lf 11611119757) (lf 119861129830486) (lf 11611119757) (lf 11611119757)) (node (lf 1450033) (lf 1035947773948379200) (lf 1450033) (lf 1450033)) (lf 16174948559) (lf 69826438225983)) (node (node (lf 10256632915856606773254) (lf 1053941279321047092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1117018066544164964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587355) (lf 3457325)) (node (node (lf 1297071879269629968) (lf 981884785868062764) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115624272032) (lf 16443228222) (lf 106115624272032) (lf 106115624272032)) (lf 9076870067985174806694) (lf 3359091))) (node (node (node (lf 4630683653) (lf 864791188308672523) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 7379562420672666271798) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15772377291) (lf 108862389141536) (lf 15772377291) (lf 15772377291)) (lf 2007267)) (node (node (lf 1695879) (lf 128657491320938) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 8486466154184659615816) (lf 11879686289) (lf 11879686289)) (lf 14698569875) (lf 3293443)) (node (node (lf 14563942549) (lf 119859653607488) (lf 14563942549) (lf 14563942549)) (node (lf 1515701) (lf 9150639028225121796196) (lf 1515701) (lf 1515701)) (lf 14967054497) (lf 3350935)) (node (node (lf 1319057) (lf 981902378054369324) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 81372987424776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177963) (lf 3408255))) (node (node (node (lf 1122439) (lf 900825487650652224) (lf 1122439) (lf 1122439)) (node (lf 11068262641749675245580) (lf 8855401025763917086774) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129755929673868) (lf 12752191550) (lf 129755929673868) (lf 129755929673868)) (lf 8121147479)) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 8634112164368642523208) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 3162383)) (node (node (lf 14698127515) (lf 1026938373254447190) (lf 14698127515) (lf 14698127515)) (node (lf 35738356211743) (lf 1103478674856214536) (lf 35738356211743) (lf 35738356211743)) (lf 15504023779) (lf 3211601)) (node (node (lf 29140078338083) (lf 9372026947921477763116) (lf 29140078338083) (lf 29140078338083)) (node (lf 56629748359235) (lf 96766150443016) (lf 56629748359235) (lf 56629748359235)) (lf 62129856897103) (lf 105563585773575))) (node (node (node (lf 352267) (lf 963880277192015879) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 8855491097756464660534) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 122058944790596) (lf 16040730831) (lf 16040730831)) (lf 16577781943)) (node (node (lf 12013723795) (lf 819749700650844204) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 8855464093750886432854) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16711885001) (lf 3178789)) (node (node (lf 6375612447) (lf 1144039660147687524) (lf 6375612447) (lf 6375612447)) (node (lf 17114325175) (lf 16442884116) (lf 17114325175) (lf 17114325175)) (lf 1099008066820260036) (lf 3359079)) (node (node (lf 125905692565637) (lf 9371810779537410097204) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489772093574) (lf 81373255860236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 140203907735727) (lf 131951865454704))))) (node (node (node (node (node (lf 286739) (lf 864785690750451723) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 8855337974269622157364) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 87970325725196) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485231)) (node (node (lf 1663115) (lf 119860190339144) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 7896107289032050409536) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8781623065464292442182) (lf 16040714439) (lf 16040714439)) (lf 25233924214)) (node (node (lf 3556941843) (lf 1035922482765021228) (lf 3556941843) (lf 3556941843)) (node (lf 34638307581975) (lf 9150621006130030886998) (lf 34638307581975) (lf 34638307581975)) (lf 122060489244874) (lf 3260711)) (node (node (lf 10805829787) (lf 1144042958682570858) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588483047582) (lf 1103490771363348516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1892455) (lf 3391851))) (node (node (node (lf 1335443) (lf 119858847449099) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 8634103146174271488052) (lf 12416589989) (lf 12416589989)) (node (lf 972888033719779464) (lf 114359276273686) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507057660081)) (node (node (lf 81605370723245044590002182) (lf 1080981567373705302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 8634103152771341254720) (lf 62125695672337) (lf 62125695672337)) (lf 16174948497) (lf 140204310257855)) (node (node (lf 14429708439) (lf 900819991501799478) (lf 14429708439) (lf 14429708439)) (node (lf 12416639157) (lf 1144040763820064870) (lf 12416639157) (lf 12416639157)) (lf 17114587343) (lf 3309873)) (node (node (lf 106113677910173) (lf 7896071249239915102252) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 16443293766) (lf 5033746499) (lf 5033746499)) (lf 1630363545429098538) (lf 3408249))) (node (node (node (lf 10000375941) (lf 119858981683211) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 981894682143948854) (lf 11611234467) (lf 11611234467)) (node (lf 15906513099) (lf 93469628776486) (lf 15906513099) (lf 15906513099)) (lf 2023603)) (node (node (lf 1140957193) (lf 136354072559623) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 1026940575230492744) (lf 12953460881) (lf 12953460881)) (lf 729109) (lf 3383707)) (node (node (lf 14563942537) (lf 1116998271174115392) (lf 14563942537) (lf 14563942537)) (node (lf 2039993) (lf 9150639029324633423974) (lf 2039993) (lf 2039993)) (lf 14899937440) (lf 3522881)) (node (node (lf 2885984291) (lf 1080983768879988780) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715013) (lf 87970057289736) (lf 55530236715013) (lf 55530236715013)) (lf 1974509) (lf 94568470077484))) (node (node (node (lf 1188959098322862084) (lf 1026926274868150283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292645) (lf 1053962171786805302) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 999907981276201030) (lf 6376005711) (lf 6376005711)) (lf 7986798679)) (node (node (lf 14027071633) (lf 1117019159478976523) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 9150639012831959007304) (lf 1466531) (lf 1466531)) (lf 9076798001593970114710) (lf 3326223)) (node (node (lf 88521223397525) (lf 1144031963566293078) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575607) (lf 1103492968507588616) (lf 12953575607) (lf 12953575607)) (lf 15504007363) (lf 3359063)) (node (node (lf 11611185315) (lf 8412535051706494795828) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 12349145096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076833839) (lf 109961632899144)))) (node (node (node (node (lf 1106053) (lf 119858310512651) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 8412679166894570913844) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 999900281742016524) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017710)) (node (node (lf 9887652990688889487364) (lf 1053952273028038728) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 8633977051981774651456) (lf 16040468655) (lf 16040468655)) (node (lf 62127843385361) (lf 118761215164496) (lf 62127843385361) (lf 62127843385361)) (lf 136905708437688)) (node (node (lf 10537312389) (lf 1144008873822109740) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 9371999949413457674326) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1826911) (lf 3195179)) (node (node (lf 10671579287) (lf 7379508371979579588652) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 16443064362) (lf 175926223028256) (lf 175926223028256)) (lf 13208400238163494748198) (lf 3285391))) (node (node (node (lf 872488965) (lf 1035926877187244043) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 8634112153373526245428) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1486230763019452426) (lf 90170691190816) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 132507124760752)) (node (node (lf 1433745) (lf 125358956118023) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 9150620994035402981440) (lf 11879702701) (lf 11879702701)) (lf 16174948497) (lf 140204243140798)) (node (node (lf 10805764245) (lf 1035927980323160118) (lf 10805764245) (lf 10805764245)) (node (lf 136902151184567) (lf 1117024663613931632) (lf 136902151184567) (lf 136902151184567)) (lf 122610245099679) (lf 3473717)) (node (node (lf 12953329823) (lf 7896107278036934131756) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 16443490398) (lf 14161584323) (lf 14161584323)) (lf 131407411962027) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1035927976698888203) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 8855337975369133785142) (lf 15771984035) (lf 15771984035)) (node (lf 15906513093) (lf 12349423658) (lf 15906513093) (lf 15906513093)) (lf 1108019663920054450)) (node (node (lf 3288473609) (lf 139652607492103) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 1117012567778066504) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1761367) (lf 3260681)) (node (node (lf 972878684649324680) (lf 1026930676673052744) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12752142506) (lf 9372026982006338224234) (lf 12752142506) (lf 12752142506)) (lf 6913040483) (lf 3293511)) (node (node (lf 12013838499) (lf 8634103141776224976940) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 7453232278088559411208) (lf 15369576645) (lf 15369576645)) (lf 1941677) (lf 98966516588596))) (node (node (node (lf 1122437) (lf 1053947873035026443) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907620) (lf 8634103147273783115830) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 13960151120) (lf 7449731147) (lf 7449731147)) (lf 16712130791)) (node (node (lf 1812127763) (lf 1117021358502264843) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 9372062992111659581512) (lf 169328347856916) (lf 169328347856916)) (lf 66526426882121) (lf 3277079)) (node (node (lf 720662262378037388) (lf 131956026343536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372719) (lf 1103490769752735756) (lf 106115691372719) (lf 106115691372719)) (lf 8634112179769926238370) (lf 3514795)) (node (node (lf 12148121765) (lf 9371765743541136310324) (lf 12148121765) (lf 12148121765)) (node (lf 127007486189767) (lf 107761266884616) (lf 127007486189767) (lf 127007486189767)) (lf 140203907735787) (lf 125354795655268)))) (node (node (node (node (lf 1597573) (lf 1053936877918584843) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 9371909858729212428340) (lf 15503646887) (lf 15503646887)) (node (lf 12101460469257547055112) (lf 107762072190996) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 9372022478413690945710)) (node (node (lf 11611021453) (lf 1117002668079775816) (lf 11611021453) (lf 11611021453)) (node (lf 12819226791) (lf 8412679173491640680512) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 130856380121176) (lf 16174948559) (lf 16174948559)) (lf 2007277)) (node (node (lf 810733704834072708) (lf 119858848301108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 1035953273251348580) (lf 105015642742935) (lf 105015642742935)) (lf 12913288357382309134366) (lf 3375405)) (node (node (lf 14966579351) (lf 9371756731943835041836) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 1103512762401538096) (lf 106115691323553) (lf 106115691323553)) (lf 1071983720075411622) (lf 3457393))) (node (node (node (lf 1409392645) (lf 1053941278180196404) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275464) (lf 9150666023434607001652) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772278987) (lf 999900283084193824) (lf 15772278987) (lf 15772278987)) (lf 811059)) (node (node (lf 1695883) (lf 126458467762187) (lf 1695883) (lf 1695883)) (node (lf 16174686383) (lf 9372062987713613070400) (lf 16174686383) (lf 16174686383)) (lf 14430134467) (lf 3187075)) (node (node (lf 14563860617) (lf 1144014371380248630) (lf 14563860617) (lf 14563860617)) (node (lf 12953526453) (lf 9150621013826612281444) (lf 12953526453) (lf 12953526453)) (lf 140202699579551) (lf 3424567)) (node (node (lf 10805813393) (lf 8855337969871575646252) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 6493884492663606050824) (lf 15235342531) (lf 15235342531)) (lf 1071986469458493610) (lf 3416479))) (node (node (node (lf 188423) (lf 1053942377691824182) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8412679167994082541622) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756332376260) (lf 12349472816) (lf 129756332376260) (lf 129756332376260)) (lf 2023543)) (node (node (lf 5436219409) (lf 1053967664244621323) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 8855464086054305038408) (lf 3557187603) (lf 3557187603)) (lf 103367511405016791359471638) (lf 3195149)) (node (node (lf 10671595675) (lf 1117002669220626504) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 1103469878763061256) (lf 104465551409306) (lf 104465551409306)) (lf 7181492323) (lf 3162443)) (node (node (lf 15235113123) (lf 8855491092258906521644) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 93467615510536) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856929871) (lf 100066028216374))) (node (node (node (lf 1138699) (lf 1116998268757737483) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 8634112154473037873206) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 111063828348996) (lf 14027448523) (lf 14027448523)) (lf 17114783959)) (node (node (lf 12013707411) (lf 1144050653854679160) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 1080983771698561110) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1777879) (lf 3211553)) (node (node (lf 87971467526284) (lf 1053967667600113764) (lf 87971467526284) (lf 87971467526284)) (node (lf 140200686117023) (lf 1103478675661520916) (lf 140200686117023) (lf 140200686117023)) (lf 1603336999258325028) (lf 3457381)) (node (node (lf 15369412773) (lf 8412580087702768582708) (lf 15369412773) (lf 15369412773)) (node (lf 7896134315035445444742) (lf 114358336749576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507192058063) (lf 128653330300939)))) (node (node (node (node (lf 1597575) (lf 900818890580885556) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 1080983769416859700) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125765) (lf 122055723565076) (lf 119310502125765) (lf 119310502125765)) (lf 202317723713584)) (node (node (lf 6346382602072256233604) (lf 119861129863254) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 1053962172457893952) (lf 62125695688749) (lf 62125695688749)) (lf 1712329) (lf 1720444884563640414)) (node (node (lf 10256777031044682629126) (lf 1080962877085319220) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 1144039664308437092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967070879) (lf 3522861)) (node (node (lf 158331889238032) (lf 8412535047308448284716) (lf 158331889238032) (lf 158331889238032)) (node (lf 106115624206496) (lf 1103490773510832196) (lf 106115624206496) (lf 106115624206496)) (lf 1925227) (lf 3391859))) (node (node (node (lf 4630814725) (lf 900819990092513334) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 981890284097372214) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 114359947362336) (lf 129207314800843) (lf 129207314800843)) (lf 2007251)) (node (node (lf 1433759) (lf 131956025982983) (lf 1433759) (lf 1433759)) (node (lf 16174686381) (lf 8634040106774604464200) (lf 16174686381) (lf 16174686381)) (lf 981902380672499858) (lf 3318163)) (node (node (lf 12416360585) (lf 1026926278626541632) (lf 12416360585) (lf 12416360585)) (node (lf 16711622837) (lf 9371999957110039068772) (lf 16711622837) (lf 16711622837)) (lf 14966988961) (lf 3375425)) (node (node (lf 1581217) (lf 9371909854331165917228) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 82472499068936) (lf 1613893) (lf 1613893)) (lf 15906726117) (lf 3441023))) (node (node (node (lf 1237127) (lf 963875882433953856) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 9150548930943806783542) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756332327052) (lf 936856486981271620) (lf 129756332327052) (lf 129756332327052)) (lf 8121147447)) (node (node (lf 14026940557) (lf 1144039658738401380) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 8855473093253559795784) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 3211535)) (node (node (lf 10671579283) (lf 1035945572509204566) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 134702523547656) (lf 69823350956087) (lf 69823350956087)) (lf 15772459235) (lf 3342673)) (node (node (lf 55528894275619) (lf 9372062976718496792620) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 882806691161735176) (lf 47834058006599) (lf 47834058006599)) (lf 62129856897071) (lf 105563586355264))) (node (node (node (lf 614411) (lf 963880280480464968) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 9150639002936354357302) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 130855037943876) (lf 13893198023) (lf 13893198023)) (lf 16577650871)) (node (node (lf 14161207443) (lf 864785696924631084) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 9150611998930776129622) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1777865) (lf 3195173)) (node (node (lf 2080595991) (lf 1053968767111741542) (lf 2080595991) (lf 2080595991)) (node (lf 17114325167) (lf 1103512760522489876) (lf 17114325167) (lf 17114325167)) (lf 1099008066820260004) (lf 3408231)) (node (node (lf 8412526040113556504708) (lf 7896107282434980642868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 6272586616372495335436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773485287) (lf 136349911933048))))))
set_option maxRecDepth 524288 in
private def p24744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194434a406780aa019a034c05500d1082602c8208847f01f411f415580f605521f2c05b07c9022e03c808a87c7016c1f143e780b60f9a106c0590419047e02b811e8243015c090411d80ae0472217c07f085d023603c808c848301f4120443180fe10c227cc65109f11e063d587a08eeb1eac3c047378f561cda3b7c7ab0ee91c663db8718801b1e8c00647578f66349235ac7b30d691d263d987568e8f1d243a347318e921cc238fc7490e3d1d963b787648eab1dbc3aa47838f321e2a3bec7990f051d4e3cc87528eef1e643bb46398f7618e23b6c7bb0f091da63dd877c8e7b1cf43b6475f8e7a1d7a37fc78f0ed11bee3c786fa8d731ed435c46bb8f6a1bfa31cc79d0c71003635d800c8d731ae400646b58d6a00320cec0cd00aa067268bc0591a2d338e0428ce299bb021466e46938ca21a4a2bfc6530afd0bee32a82fa85fb195417e421b80c2086a128c08504a10fe603183f8825b017c096409f8102027a2bec6530af9161632985848b03194c2c045838ca6160a17cc65505f10bfe32a82fe85ef195417b46918ca21a42650c08319410596041816487f7018c1fd43fd80c60ff21fbc06307ed36163378cea999719546654cc58766331264dc0611935360e22986989b030a6c69f4d7f8b961a620cec19d00cd35f62b5802c9af7098c699c72f0e3b1e6438e468d819e34ca27cc4f90ce21a32391c27b01a60e2c155470f8e461c3a6bcc5cf08ad0ffe03183fe8e1312d428646bd801a1af438446e387560f5a105c0590415029e37180a69aef13fc2a54d7581d211e40624d7381d21c0623d80c4811f1c040474d71856a03126b7c2b7018935b638386c89ad71d243a383929ad30cc418d4d678b161dac3bf4d1784fe345a3acc7b50eb1359604282890189358e16280c4999b029c666811e8887021c2214d6180c20a2c0624d5f894618c2249c61b0925357618380009aab35542214d5b805e023a6acc6cd0e21355e2318055074e102c1f24d55803e03126a9c0dd0c611b9e25380c48dbb1b9c053406b814e1b743d986c900d5354602a811e9a4b1b740534d1985920e7a3cfcd1904151dae3db879f0c711bc602a86f080db015403646f18066019a003c0551a25000602a80010ed61c24104800700063492000c0550da21bc4000473b8f1e1cea38ac76b0e291d4639e87508e031c0405346df8dbe029a272c0a70922139436e4d4f851e18a26a6cd490725067637c819c8db71b3436c423d80fa08f2136c7150ed61b6a024c08101ba09b40244d4b837e152a6a4c7a90e851af63b586bc9a8f196434347a98f561ea2372c6e5014d1d863db87609a8b33fc1764d4383720e7a6a0c4a30c5905b606d816c8f731eec3dc8d049a7f11f40624d3d853a08da020c0d900811c363d9870c8e0b1e8c38246f98df21b363d186cc9a6701646994d3b875a117a69cc2ed1a6f33fc3434d358e1e1c8c1564d338062019a680cd010d0d1b5e3da86d68e431c841564d2f99461dc268fc6391a3e1dc2024c049013d274e0dc83a28e9f016469747018dba1ecc36a40418102010404f46bf920e246c0f089748d6f17544e940058e021c2435b86bf0d921d3c00246e18dc2029a002c00500d51d363d1874c9a631c243b5874e9a5f0724105400180ce000408e4d2d8dae1c8e3da87229a57021c694c47701891e5e3cb80a68ddb1e8c3764ccd8dda1e8c37047978dc6333408e47278d7e1c9a002c00507c905b6040816d0f2d1ba63d986e89a4f015c01980cd1a27019c0538d130d91348669087008e971ecc38046f38f6a1bca383c7b30e951bd637a819e8ddf1bbc3c787069a4b04740338d238dd234863d986c89a3f1eec3ce4cc3810e330a68ec1b90a91346e3de87878f6e1e1a68cc709014e1afc3724d178392082268ac2ab0e43029c3908d138f661b723cbc047013d1b0e36187969a23143c2a44d0f8cb21b1c3504ca78cb2329a686c49f0c511ce62fa86ac8d8b1b1439c46c78d8e1ee2685c129063d342604a845e9a0f196c3424d058cb21a8a681c6891a030bbc67fc7a70e571edc3954cf98caa33e2360c7a90d821d0c1c646c78d8e1e943444cfd853a0e3267dc66707c2135267cc2d905f11a3e328868e99ef19643444cf58cca1a8a1a0c11106811cce3dd87328683194416d834105f133ce3dc87bb0e5133c616982ee8f431e8431c4cef8cda1ab2676c527059933ae328868c99d306e42a547678f761d9a673c35106a60b9c128472d8f561cb2166c2cd05720312672c095036e05ca671c1d7052a0942670c1b5012a05ca66fc63d0d313376148825099b7170421e845699b319941af830a99af0d441aa8cd5810a0734149825099a70db41a84cd18caa0cdc17b4ccf88122fca666c78f0ddd332e16d82f6999302141aa4cc7816e02f401641d1839e07443274cc580c611fc1fb4cc38902110a660c6290c620a3c65fc489018932f6321864909c11a4e33786928d2b13f434a4cbb8ca21a523adc0e5059d13963d9875a89bf139432284de997311e4031841d07560fe265bc63f0d3132d6343857519671e9c3b9c7b70ee532c631f8caf8b9e1a62656c64d0c8a0cc410b831e99571934322818f03220c72654c49909560312653c6870d4232963d28ca38f761ee2650c10302c9327e32f8688993b0a943114c9b83a60a4410d4c99854a097a20ac3e10829) (q (ReplayFast.packedGroup 6 0x6fc7454709810e020c3844e99836205ca74bc6550d313a5604080831d2706cc0b94e91893e152a747c08302e519c633886909d1b1e043df4e8b8a46151a744c5ef0c5907560ea81d70c9d3a1e02c81c50d693a1603f846d0ead3a0e14181850dc12ece06580d317653a0608982fe9cff19843504e7d81ca39ee0c580c49cf3039473bc18d018939d62e3862a8f731ee43d24e738af639c665986869cb7017c72d4e6f896a37da736c5510af139ae72980c501060d52734c6490b31399e6e885a69ccb187c731c6c30f5939866f78c9e9cbf19c472b4e5d8a9e155c5374e5b80c6137a72cc2550479348e30d85a31a4505fe2c8821a81df05fc0774e5789ea33aa696c0391a591b6e36d808a9cab172c2be4e53810a0a4c0624e518b8216d2727c2e90059393635c86ca999b015c6664e4b80a200b2724c67119d5391e2b38e458cfa193a721c0b1015e1aa43094e418582173c71fc09704e11c3e13b82ab0e1e08f211fc277038e095411f4d2d84b6022c69682ac9c7b063c07d812c9c77136471cc48507f938c623f8e309c27169c6eac35911d308ec1a748e786ce0b841a748e5813a05da471c3a31b3e152a46ac54f0ae921b63b48770909f14042a3482f868a32ea3fac11105f10cee2ea86a0824b1fd409288e70ca20cec34c481585260e1a19dce3911ca213c474807900fa0cec46a85cd1c2616fc40a878d0f06238c38f87c10baa098442788e9024a239c14e82a510da0d141cd868f06b2195c350433b8b9e20546ea8e3911ca0494473807900fa1e3438f826304c2389c0f0829d10da20bc0dc833b074538e609288e71c6f19446ce4e358ae615342d94e338b7a1a62718c3b307f138be2b9876f0f1138b631b85789c5717143184e218f1a1c7c64c4e198e620bb2451c43d1b79049609287a7109e351c4744125824a23543c388a31c31383631b8572916f0b6c1aa48a3824a23543c38dd5116e10f445183bf07863882451c12511aa213c4748659116e36f445184ed0d0a1e9465187730ae615343fa85b30ba238343504125824a1e9c3c38e131c53194c34c4e2780f201f46f54e13909e23a403f807d0b8a16fc70988e49c4b0ce417f4dff813a05740ba4cbd859218aa446c0e50a86063466043ed8952152a1f4c2d306be0c32092cdff024a13c444641259bfe13a42e587c500ee127c1e7845709da228c21584230afa161402183ed07d2157c2b18443005a14640928cbc9c471db438b4e21911a127c66d4e1f82ba387621e850c9c3706cc2a24e199ba6238a70bc67f02520c7270ac24906a9384e47185a98baa16a2708c09708b5383e2af85b29c1b0d640ae83511c17190434c4e0983720e72703c43d0a0d381621c85069c07158c0164e0180ea10aa6ffc84f19ee23a26fec2c9074537ee3298d7e9bd314746f44df986da0e6a6b1c07f00fa16a2159c2b31ac537866f68548909f213c6f08df90c8a1aac2fd85fd0d5e1f1403b84a30a92062c0de80c49bf322dc3fa8de11bef05742844df58bfa17ec0628ded095e15226f9c5fd018937c63448def9a920e3a6f6c1b703520312427cde1109e37a445b4deb854a09826f4c43d1bc6141a6f0c51d116d213e6f0884f0c8a141c45b484f91c6239403f807d0d5e1aac1ac85d1053616a430887890f1a11f43d487470a92150c1b6819b09d221b41c8837d054a213c40a8c9f0b9e35d44734de191c6378435786ab0906379e14d86109bc318ec32b86770cda228c47384ed0d121e9c3c38de09bcb1c7c1314de38c7e333a6f0cdd31afe23526efc359071d377612485b49bb7050c0b84dd984920d3a6ebc1cd04a137562e085cb11c623546e9c07f00fa37326e8c7a90f11373e15d839a8d4f1a9c1a846e788f61b9a6e6c5510b55372e67080c5010205ca20fc3ab083e0fda69dcd3b088537261f28d6d00d11c060c680e70e01371e2b285b29b8b0a3c312847d0c21370e04185270a3a031400d81649b83173c22e4dbf89fe15126dec4b50a32141a6c8c5bf1b21348e12a81c71a4536ee04e81729b7300cc0344d8f8c2a363c3094d7d8ada35f26dbc28d059d36d62918542876f0edc1da864e9b6711e41fc442188420ff26d8c5fb0d5536be16c82f69b5b017c0ca80c49b5719dc29186ae9b5317042dc4da78abe15f26d2c5bd1b4717bc2db46279b460e1a190c02f06410556313869881df03bc0aa4da385c20d526d0c36b0189367e14681991ae536762e386989b37066465f4d998c2a184c6cbc5650b7136562f880c49b0303cc09646f7832a017c6c0419f833e023436b86f69b270ec41eb4d5b8912356a65fc29b197d36462af85b89b1f15942cc4d8d8b7a16e237cc6f9033d356e3548d5a86430c84033426d84ae09b26c5c3d70b96116a6c4c47907ed361e176872b0e820e326bac6510d311bd63ab86f49ab70a6c30a4d598b72157c2b681fe9aa30eac1ff453d8a7a33aa69ac48707560fe2698c6390e51349e2e1826e9a4b12843184d2384ee34d411f4ccf8b821a62664c6a905360e1a3ddc5c304e109b6045826d047d1ede69180668f6b356403447b38e8e0e3a1d8c3b1075e193a3d5c6770a461aaa190c6cb0dae023218cc3190c8e0c823d1cd3107c9023e03c808e8f3f01643cf400580b600123d0c1791a4d1e760418cc88f33018c6ba478f82f235423c5c0791ab51e162098cce8d2b) (ReplayFast.packedGroup 6 0x18c6348be300c60e6462c8c19181e2f8c0008b5f17be033c031806100a6307c2228c4b190209e434686c90a7e32240c18e84983305245f14c1788aa1a62607cbe316be018c642854118292ff6152839287330e645fe869887330e646074c1598ea103c6414c0f817602ac2e38f4c97fb018c5d34bf1830235725f1cbe300c630f25f1cb5f000203340188be317bd2f960bc86f9819a00c437c4be382f21be25f0c50508b52e860bc8ba097bf017c0318c2497a701f40e486b89767032404647af8b8e15fa3a8c67f06451b7634287af082d0c26031805d17e62fbc2018bf680030c2402e800117cd145e03180610cf61662209c19b00ba014c20986dd176603245db441384f2104a1f3c47102fa02f405d805d0ea21cf41f385170b0e162434d861517f52ef62018bee974b398c30e400180020c2402e81431779104e13f8bd286130c2401a840f08260004607806300be309464181830a8230f45d0c0cd0df31be40334b698b8a3b32184c3090826018c63a48218f5a1a2a209c30900c63ccc0008309080e050c60b4309882600040a180011042372460d84510a822ff41848c149043208402e840b177920860318821183122ae0e282089043104c0a180008f0b176c2c544d18bb60d7c73f44139e8e31bc209840b1e49104e0318c68864319743444309819a0c82000c78508023d2c5d0806300c2312c031805f184a104c0318c5904f23d2c0678c0f03062da42878e5b00020c241828ba509a20d1c19e88ab1a0220825d2c063174a1a642278c8496d33cd47a54b5f80c601745f9441380c601745b484131e6a2f845f28b5f080a30745ef441380c62f8c209840d081631b2209cc650826318a204c05d17e210225b4cb69181d321663a841119092da62008063191e3c2c5b48f53174a10445cf4f53880e103463d4c8f8a1e3d542a34bf1881a323a3c2c06300ba3d6c3c28f5d1ea62fc27aec40d17ed3d6e7ad8c8f1ea53d6e02e8bf8991f102c6474f558d3202ec05583990a8605547a6c5cf059d303e6078f4d1eaa102c2068c8f1eb310045d0c407081a2e8460e8c7a9eaf07841798ea70af52e867858ba09eab303c7a68063183e303c0318f5519091d3e13f874e9eab3d34208806318ea2e9c60e4f5380c6307a7a6cc0f00c601747a68bf300ba10265fc805d08122fda7a8c7b91a8d2f8e031805d17c22f942048be29e933d245f94f4f8b921a627a6cc0f1e9701745fc8f4700c601745f9805d1e9310145f74b6980c601745b48b65080a2d8a7a3c401089e3d1678586989e87197c69b8cf09e17007c007865307ad30762278698981f3074607805d02862f9a633c15d1dfd317e33c8f0a981f30746078407081e0efc0318c5f0a76319a62fc0630286317a607cc1d181e14ec0a18c6f00c6324e2058c68986f007c00785cb07ad303e6078143027a30da607c063181e319e0a18c66981f102c6498c7d019a11440a18321181d3d063d38f3f8e5633c260fcc830826321260ecc1d00c6306260ecdc90816103460e8c1b0a76307a79ec6851e7718e43d24f398aba15fa321c6490c86138a3d7c7550f5d35761418d5c8b371cac17945978b36190c2cb4f37805e344a79ac06318e210346344f3398c2101c6344c5f98c6101c62f4f3188a23042797c6590d3d3cb621e85b29e57173c04e845e9e0307147804f0d8cea3c32794c72b05d93c9e0f0857a9e4b01745f34dc980ba2ef2001c00b00063722791c05f00ba2efa790c05d178d3c7e2598cfa865f19cc197868e9e3b173434c4d8785a6361a78dce1911a93c663368cea9e2f018402f867305c20c7a78ac35f19ea3c4e1c687470f853c46007801d0b96173c0ff4f0f82ba05c2786c06300c217d42cd4f0b80c2017c1be82e106453c26030805f05b20c7a783c66d068e1a3a782c55d0b313c0e336868e9e0309e43cf4005800a082a77fc2e106a13bf60e28efb850a082a77cc6790d593bde06d8169013d3bd625b8b058776193a454cdef0d15229e4538dab0f56197c1be865b0a4624cc73788a892c713cc2a18e5b195122a614d8a691646230446283850c120314779896e914f196c32e865f0cae297445388a9160a2bdc28e86af0d560e0c1c28609018a258c779c4a51bc13bc669d845a9ddf0cac1ce4eed838212942a44eeb8946152a774c7a70ee615ca773c5f51dcb19d43554ee38cfe193a770c6731dbf0ccc3484edd87863b6e2a885729db30ca467c4ed78cf20dcc3574cff9dae1ddc2ba86330c6e1a1c67f82f09daf1cbc3d682f11dab18d43434ed38316394a768c3450d1d3b3e21e845c9d9b15742be4ecb8cfe1372706ce0d05dd38be2a88e2f0b490f4e2e7809d04e10f2e1e583d30059365e04380851b2d3b261cd829d0c3d3b1e3b787949d8b15442ba8e199c321dea6c5c087010200940088d8b08b11ce633a87389d870d643564ec19c46097a75fc0870106142a75ec66f0d1d19c627a86709d7706fc1d14eb999461a82755c087010a36440408025002217047554da38b7a368a75bc5c50d313ad616486309d6716e42dd85bd0c293ac62e886a09d5f07dc2bf4ead89f61382751c5c71d453aae22e845b093e0f5a754c5751d4f1ddc3974ea58102020c0ba4e998102020c74c4ea3810e0204251845a9d4315442ba4e9f810e020c28e850a9d3b021c6de88109b47021c0428da29d37))) (q (q (ReplayFast.packedGroup 6 0x32243444f2582b605d2791c0c1070d3c863c4876f1db53c2e000889490bb000442e4efb86be3982447c001111d3bce09384de9dd3179458b4e9b803e3a6a76cc4b7005935366a686889d9b19941af86a09d3702f42214e878776110a742c2b30c593a0e2a18e7d89161872077c5570cb603ba726c3bb075a15f2707cccd058b0b143df4de5879e3b326e8c55d0b2537262ed8d0e831f0c740c780fb02c9370e1af89ea98070db46014d8189d213b4278854309ba127c4a54d5d893e150a26cc65909b21e22675c55d1991338e3c38cdd8f261872666c6610bb61a7a664c66f0b2532fe2ea85e515bd323e15f862c9913166c3d34c85805a0ba463ec4b90c9d31d61ac8f5098db0e0462c4c659a921a1a631c4a31a7531663578c4b8c761a6261fc497090618b261ec2931de6394a36dc6db02a130ee0ae8cb10a111ee63dc8688986f0f842c54c33857609d21edc3db15c930c624f84fd0a8530be6518c1c985717546874c2987a2117a613c73105dd30967a08c9e984316a42ea85838f061f0435041fd87aa07f42c142c58f52351a055c0ab012e0b140164c1f837e152260ec5db1cfd0b1625382c508be014413a481f8002207a60dc1f30b0930661e18e72982b196465a4c1383e615fa607c0010fc9301e6e885a8980b0a543154c038d621abc33a86c697df19b43574bed857a09d25f5c24302c203125f4c6590cbe27ba136c0cb04d91e16330878497cb01647414be38326370a346c65d0d191836245860c81b3020406c43098b860c225e9c05917a52f7e7a98c84909f06cc4274bdd851a39f25edc4f71d352f662e38d2480a7064c029420381ba080a0bfc29902fd2f561af8cf497a30664664478b818e1e2a5e7c2db069d2f362df8e0e9797044476c45af8b5e338a5e4c15d0a152f1e0ae8bc58a1219341aa4bc389120a540624bc18c8e0d3a5dfc29d073d2eee0f0826297732ee440985bf102d2ee62e685c311ad2ede2d488e089b31ea4343441f8d1e33ac2ca8593090a136420f821f0b012ed66e981e11bca1e325d9c2e106352d7e1a38cba96b71e3438f826095c713f467547c586da1ab23dbc3731df11c8e33b86ac8df3157c2df857e8de705e46ae46ed8c9a0c7a36fc2db06a11b6e6c081528daf095439146c789060a542d88610800b000c00246bd98d631cc2d18c4e8d1b13b425984d68c1f199c32e8663169518362058c1488630f6c57185d315d10f6e2ed85d515b900be01783da881315ec1f3cec70c3d036602e80d9197d0486377812087bf15a401640a58cb202921eec3ab1b11074e0e98cdc87b7031c36d8066874b17042b5843b0b650e6630680c30c1d0c26124826e840709a40cfc04b013d047632d854f1dd21a1a077cf3b0d0d00f62c48efa8003017c1cc803d00023c8c2068c28800300f400080ef023a14ec2a0805f033e080c0be8c2a8407017c610419f8a82017c37c8c20823b017c02e803d177d03be01e8f23073200f402f840b184d0296363869e81471c0c105403d880200f461b8f4481171b0434540538a0a059201ec0a50406022c000839907b60c24077814907be3c84075853b07ba0e9401e817900ba112402980a308e2067c5dc405380c2017402983e7179604745db43e782f203ac030805d01a6067c5da840917710f760bc806100ba2f345ec8bed04f2034c2698471199903be1cc8203014a0c241ef83db0116052400080ef07ba11ac02e8bc700ba2f74030805d17a2034c0bc80eb00ba014c13c8797060e2fa21eec05d17e903be1cc8203014a0c241ef83db0116052400080eb00c2017402983e717862f3c5f58bdb02f20e9401e80d304f20f743798bd317aa0d2c0778bc0882705e40698ccc87cf0e640458203014a0c241ef83db0292000421883df0292017429d83e702f2060c5e243e78d1a1a6405d805d003a370425185c104a22f1c030805d17a20e9c235805d00a604742098bb909a60f9a346c69708b910c623580eb00c2017429d8d8316d62d5c5ad8b5d0813060c26980d304f233321efc3df00fe01742248bf487bf01e402e8bba87bb1bac1ee86de8613029418443dd87be047a1edc0a501160e64000830900ba2db41ed862517f60184031859700ba03ac0308053044e2f445f78bc90b120e9401e81c50f8a1af477e43db995e02ec0558343059d0296101808b02920e6420383db07ba02942288c3a814b0f74101808b0292018461883dd073200040188203011603ac204814900a6301c06380a5044e30ba204c3dd07b6080c04581490732000420480c7019e300a204c14901d630cc34686c90dd22d7c204853b1809102634686cb0dae00c404643dd87b60e642038001040605e4066803101d614ec204819f07ba2d7c6094409819a11443db8b5f18f90f7606687b687b70e6400082030812022a052c079038a029437883db1c9902960e28079018e1bc436486e90e963a1c08f83dd014a082a204c14908162f9461f4203873210241018f590731080e1cc8f4b0811022e02e808b17cd047601b807901d605e45d980c90db21b54376800d0eae080c08e408b8732018c205808b018e3ccc7988c6e8117000401880670732102c00080310176018c030805f00a6007436486cb0e921b5c7998c49184631bc075844508a231ac608846b074e10c40458bd30b3e094c1288c4e96bf060c269811e8733) (ReplayFast.packedGroup 6 0x12042418f689fe7155c2e985a693c7197c32e89e29fe316642c982150c253fbe0c581709fdb0d441a980851c9d3fae041808506a53fa6727802d1fcf056c7d04f7b86fa19e47ec834f026a3dea727c2e71c9d3f761a98351010a191c7ee4fe586da0e727f1cb4d054a27627f0c2a507193f7e14482509fbb0db467383531fb70a543564fd985c20df433c8fa306453f5e1a785af0c9d3f561b686ae9d6f194c75b4fd38baa3cba2b1c65305ce158c3274e7f974a33da709c5570bca384c73f4fd1854a2a520dac1b5073d3f3e33e82170aba16527b5c67d1ed53f3619a83591e273c4c3504fcb9cca351a7e4c5db0c393f1e17088e89f8b16642ca848707ed3f0e05f819919cd37962e58de49f833b341af8f12866b19cc170834f03a60cd23a1c71b0e860e341c9835903360d3c0bb823b011209821c8c2a50e361d0c64c8265047602241a7817706b2066c1c847458e3a1d141c64fbf85c20df41a84fbd85c20df41a74cff83c23ecc2658cfe9f6b196c32f8a769f13078432c8fb49807300c7c44fbb8cb2197c5404fb996522a7c4e28b1914ce3ede15281e11b0d3ed66a38f29996a1e9c31b8f289f6707847398f271f6318d470c4faf8e321e9a19ac33517653eb64e48f6314d53eae2ab8b369f5308942cb4fa794d62a8c1af8b329f4b19f42b4864e9f47074c1a74f9185c23e4407a83549f430d541a8829304a13e7e325834e9f3b32cc34244d989b23cca7cdc10519e13e662b181eb0afd3e067c08e6c9f2f034c7804d1b8bca3ccc68d8e7e8d831b043434f73870e0d3a77bc5d1053a18b274dc2e106ad39c60f08c8f86be361a61ece711db51f5e14e8f7281b712cc57c40ab8b8e02ac06d84a312da11de0d9854881b702ac23b8c8f0156128c2a487d71d36021c2218d3b002e036c34c8ef7013e19041aa8351035230f2647c0ab085a128c64785d1090634ec04e89690aa216943c4876f1dba253415f8d249f2b01441eb4f938bca198434f4f3d85a63cf262cc21718b111de726847708853e4617083551e8a05927c6c63b0c7a164a055c5c701553e261b68bc09eb70dec72947cf82c20e0428486450d5d02ae71480aa8f8f196c278855707c21f1c34447698ed21e923e3c7ad0efa162a055c7c71cc23d6477380ab0f9e2474484897712fe24c4754c1e11c47153c4f4cea91e811f3e7c485d11cc23d6c7ac8435085a1f3c77389e90aa216943c4876f1c4623fc4a0892503c219a41698e6d09821e02711c5510b4a1e343a387890ede1ea47738e231f1a128c2a48bef1f1f066c6ef4e2383c2128c7114f8d920e243447e86690d0d27a64ba892d0aae19a416985a50f121cb43c084c305dd1f3e21689190aa216943c487a90f9e3b9c04384a30a92150c27489e912422fbc5ee86309f17153c32d8cb49f13312c35549e9993e27a2701c5570bca30da1eac5850afe0f547014cfd86b233f27c3c2c907353e0675382f28f8f38a43e34d4f9a9e18c27bfcf131d993dc633e831e8f8f02ac3e38e611ee23e047c381e11efe35d44c24f7f894610b42a88f7e9f0f35d44864f819aea24827b8ce611aea25ea415c55105a619947a0872f0e521ddc31c84c11cd91f1e055882b0f8e128c2a18e6109d2261c48489770cb2078434487a71c5b1dcc39582f305da132c7164d6b83c235166a28c9e8f8f20ac21a80ab010e35ac25185491cc23dc42a884a3010e10b43e381e11eff3dfc71147c78f8e3e0447f4f718946152449f87ef1ee135ae21684a30a861524274819b1cc23e1c2a88d6a9f0f25f432c86890f621d1c1c98f85853a18c27c1c6890f4e1dcc3958e6d09960bca415c82b1cc22472415c4351056128c2a48e61010e1f3c4898f818c6206bc166482b886a10b441584a30a861524274819b1cc2248c77d8910905720ac2a884a30a92066c6b5c6290c62174414e8d6a9c47154473683bf08be18a431880890ba20a742d28e2304c93dfe3b8876d0b4a1744314482b85c22464415815d178e0d44149837b1efb33947354f7b83a62eca7bcc67f025213827b8c6991dda19047b84f77859218b27b8c1af059a031431683691ee13dd625185489ee7066c1c94f71852a0d3a7b7c4a30a853db625186289adf0b2c6b743338ce60ccc3474f6b842e35a27b4c66d0d553d9e32d86869ad735ac2d24f65837e151a7b1c1e11e830b4c1764b0587722c12317cf390b2e08743174f3b83b63ce2799c5570bca1692758ceb10c5139860ae8e3f8d3218fc2844d8189060312636c2e106ce0d4262cc67d176511de23b87d7890618a2055cd7501563d647ad8c5918da1a641ac863f0c761424355834b02ba38fc7a0844900c61f7c3ff87d71b0215240cd8e60815710d404380ab178a05847998f3a97d70b0c31840ab810e3d7421c8247015610d461d84a30a8632c42848beb09fe303a7afc2d31ebd27a668389e89533197454c4f6186b20e327afc1db05d935ae6b5878c9ebb12f40b185089eb70db462c4f5986fa3d5633c86ae9ea719ec2c94f4d85c2391a6e1cdc3146938fe0438483053638fa7a5c7b30f853d1e0f9826e97832f043574f4585c20dec1a74f41857e09c26a2c2d31a893cee25185490a861a64320863b069e3cec02f806101760e1c0a4831e9e770acc71f829b0c593cd604d82709e670b0c13884490c6138fe1598e3f01893cc627786849913)) (q (ReplayFast.packedGroup 6 0x15ec79381db088628721a0c9c50722076c0f082fd14390cd659483bb0bb6401c59041d58eca35d40d28e370ca23fdc2a884610eb22a844e38af711822b3433184b307860d04339833506f20dec0ea835921121dbc2a4850f0d461ef482a87610eba0414266476f8336059c3ae8e6d0f661dea3aec1db03c20bf450f43419c6e2bdc4e38a691a620d0450f47599c6e11842ea875907863b7479087710ee608ec6518793069e187c1ac86a10cc63f444de475995122ae44d88663054a3f047e68a4689230d7c7a58ecc88c30eec2f285d5200e2c8a1ddcc310776063429c848509121204230849f09fa10043b78c8d1922321c06b83a7092210bc3ac875c8edf13f461883bb031a06dc29c80c309120b3c62d47659aea069471b8afb165a272c5528b3109660a948318ad107863b743bc876f0eca13340828742a0c72cc44e58aa5054a13f461883bb031a06dc29c80c309120b3c62d85d3164e401e3378ae2834b05740d283511fd30de41bd81d09d23213c2808539092a152a3bac1b91aea05cc22985010a95110e19f82f6877713f474843b9816214e2181c15d06a20da41b581d19fee05747d08ce5003a031421a851b1791007e82d8ff70772007c0dc836d212e0e7a00fd03d15462cac4e48af90aa212cc00f863b0cae19e433a906514d62c9415285d30c3e1e4c3ca879b0ed61dd43a3858d06060e3200fd03d15f212cc59585511192416c7f38ff71ef615bc510865520c6075400f84430c9e0dfc1dd8fe903a2044417e43b9a07a3f9c7fb86510cda075400f83b900ba018c846900687731944336844306fe0ee4327505b8702055c1a84e878dce3a1a778c4a31bea149c06280951de13eb61bf85fd0d593dee7fb8fd91f7a0df47bd8ef9052a3e8c8448e878272152a2b7ca6b20b63eb21dcc1570ca240f47fb83bb1d0e42642b7801507ae0ee284cc4fd1e3137d66fa86aaa12f0d3c1448251003a42568448d1d0a4e4212849c37f069e0a5435850918366423e24f8d76a11705a422d4e8782ae42242b48fe90132423c2938ded1d0e05dc027908aa11f1aac2a486091bd90eee1d883bb2115423627e8fd7893e10a2221cfd70d590ee68458ff50885007e0ab8645097e007c1d883b921163f6e1bf8fdb069d422e844845902d202542a48527018942262528495018940f67fb815d0a3a0d447d087cf06fe0074672903d01890b361b68fdd0d5a055c166508794ce35ac4e25085858e03127d8cfb10ae9420e33d864f07bf159c1ef50819a5e3f4a83fc1e11f0141f603a82349f4b3e94016507b82ba0d42295c52b20ed3e1e11d878720a11ee632c87b8904320842ba4f7d86563e1a75ac99d137a12cc79e44a18b8e128475a452f8f4e1e943c38ca31b9a3414216850f0a1514ae0ae8e6f06a23e84297852b06f200747be507782ba41dc7374e199c3239b2698c1e105a634c2670cff702ba335c7d0835503a6338283cc37d0cf23e8a802c2d3200941de2978814a0eb197432f8a54a0e707a40fa802ca0e319f410b856707d616624cbc9971e7a268a837c1db19a141b61c3829b052e165a670c15d06aa075c1a8836b1cde14ac67081d89bfb0d0c6fe50198cfe4062835c5c708bd41a616d9030a0cf0c9c66542cd8bf60b32773c5f51dce18ac6cf86288e931d2436a48218eee2082832cd9d165d418e08a81f505f93c867909050996732cc345506181ae186c13e87209e7b197c79e4f83847617442d34f819f0613142638f80a0bf29fc4ec8fe305a607846c382ed06b21cbc1a9871d0476097a82ec685196732cc75040e5859e03740728172859b17f416681b501893dfe2598d309d733ae43c846ff86be17547bf40a7814e1bfc28a4fa385c23e8c5d94cef8ef61dcc3a38793071a33bc30f42f18aa212cc31c87710e5239b426582f09fcf009c7f3503f8aa21ef43e087730e321e1c3618e6d04ca169481f86209a6319ac6988f40a0b719ac1698d30a0b302640bb4d55810e35527e1c15d08723f0c727478185a619ac3c05057868a3af282acd2f1d41414e0ed82f6a07f02241df842d207d40160f090048b07160c828c5510b4d413e1528f148d6f179435b504d83c2098c8238ea0a097376c0a0822ea09319343228edf0349411e38f877a9f87043c04c8174834b05747fb8815034a3f0c2859045889a05ca821c34507393a9e7a08ea71d4141061698ec583c23b1281fc48b08b10e4658c89c5165215ec3b78390a07b14c421a850aa0770cfc78141d59f420d54013802b097e075220fc55d083d40e633a86ac99df17441ac8ceea06f0d6411d8bcea06b0b6c819c33d0fe940c619c87f4a05f12dc327502d8baa3f2a815c42d077e115a814c7a70f4a1e1c6518e12a04f1754766481586aa20541a850258cc22af2811c2a50c3d376e0a48ddaa0431754332869e9fbb0db47ee501f870e339a80ec5d10d55406e2fd849b0c5140661988d0aa02f071c00687110479404633e9010a02b171479c50138b8a1612808c3f10b31403e1a18152a01b19dc7ea475182521d42805c5d50c393916329855d1c8940262968e6ea00f00044414e679cce1a1a802cd7b05d9400e1e7857ca003155c2f285a69fff0b4c32f830a9ffb017403082369ff702cc7e14019810600647f64ff99c9e0d3a0ecc01d03b2092c0624ff78106008c7d04a7b8cb2197c32d8a7a9feb) (ReplayFast.packedGroup 6 0x1dcc3c38ca31dba384c5008a1b135734346a785d10bee3cbc6f68d108a5f15442978a2290570a341c341d581ca007c81e82f11056075447bd0871439075641582f120b640f47fb855111ee264440681d51d6923de47b89e5108a07840ea90751f0123de64f87a70ee61cac76e8f63140220942548d9d0b8e18ec6a78ef09057416c7fb8fd90cf20df462f8f591f5a3e8c0d98e8685e319546ce41d58a4619dc6fa40e5803e40cc07281d505e2271c5948335943e07847c0865916610bc607281d5003e40cc47b833505e220aa4cbcdd520a10bc62a8852f054a1dc451141d581ca40cc00f81d5114e271c594907f143d07560729033003e0bc40ea8335943a33fc4e241d5a0b615440ea8991101a1a2c3d387731db6130479e8997133907562a882a50a5e3fdc19a852303aa3d6450089e50786197c61e4335941a197434287ad0f621b0c3a3861f0ba2174c19a8a1a932f19e47bd452f83c2208219ac6751ec21ab2178c01f01ca40cc4fa8a9f1352078465940e5a066007c0ae903d02d60d441aa8e9306b208ec04480e505e233dc3d3852f0e3228c45dd89d685e328e44ee8b4f1626078432e8f8081cb007c819815d207a05ac1a8835906aa08ec74980891f42074c12580e5003a335c7fb89ab05e20cd467b87a5194634142878bc9086a11246f68545209605c219ac9db066a2c3c32e86c085e305741aa8fa104960d441ac816b207a154461582f1137e0744259837b132d26ae4fd89f9156a26ac5dd8faf19ed27ee61589fd209a26b24f6d07305ed277e1af838c905720ac4e548f7954a2a7c550882b8baa343c67b83590f4e3e1c1a747718baa399467b4335969e0a9455a42f1854a0cd200fc01f0c823674178434189fe0fb2178c01f06820b84178816b0ee22cac0b58bdb0a551dc6178816b05c20b6c51084cd0adf2a8c4e48a6b165e3e9c7db44cd89ee11360d98e8a85e30b8416d864105a2193422681b90d3215bc3b8877516562ccc26689c915f20784178477582ba4114286477191822cac2a889c915f229ac0f08f7e8adf06e45198a1513da1544259866b0c721dc476e908f1411113617082db05a219342b787750f6611342a88b2a8f670b84326815d1bee143428f8087203e02ec7e1477593f628cc51b8a1513da28ec2a885d50966198c3d9456f91822cac230ca210aa2113657c84b30add0d063238e5708c20d043ba86411b3a0b84415844d11932a7c5968a6706be3ee2415c2db0c9a20dc4198a1d02ba3f0c2864781854a39c23bac6411b3a0b6c323864d11821dd40dc836d20851dd65718a1d153e27145948acb03c20a941e18cef0af50d061a0846183721dd41a49042868319046ce82e105b60b44783844d0aa223242308341137a26744d489c7139612cc3c0434183c20d040f08ad11056291a230c46120c5232651184610aa228344f28a01096619ac68f8edc918314746fb47818f0217543df8ecc8f673a34766453d8ba630da226cd750c8e19340ae8df70a1a113429e81728edf13cc1f641d58a46416c849896282d71464737401f803e397c0b58ce1165605ac67081d50ede128c24f8b330a562b3c59788e70786175411d8f208edf06e438fc4f70a9514ae5998b2f14d61754295848b093e2b3c76e877319b914ae0dc8d1d0a96143c2799021159e1ef4221c7731db905ae0ea852b16560754295816b0946171c6ce8e97088602244e48a2103c21dbc56783c31cda1dec38f8f8504c91dbe27983ed171205a466b416b83aa14ac4e481d50a5605ac3aecaa30a562ccc5108b2f03c20a942ea8409159e127c3ae4409878610223aec4f30eb306cc2a5416b939205ac245849f15462ccc5978acf054a175476e8ec70c4105ae3ac867f0caa3f9c7fb88c9064e0be417b8cd720e605ac77a83b108b11d665518b331f4e29ac59786650eb907562919009109e2cac7fb852320b6424c4b18f59109e40240ea83e7939228845358acf03c20b4c1a0c3c31c3107562918dab109e416c7fb909312c60db43d585d1201219548328aa313922b3c15283e71db9007e00f81d5068206e41818759094615243b285390912128c2e38f768ecb055c7fd475986820c0c595834106062ccc18181b913922be459786630baa40c451081e105e20b4c53588e706ce08ec1cf9051053a3b023a2c49f00ea13fc215434186822acc59587631fc627640ae83511f420d541ac824b047607440d4817301121d1413043419fee0d043ac85c71d2e1d8c22185c71d2e128c04a80891392232457c8a210cc61d940ab8169198215223b2c1e106a20d541ac823b04c61c5c6518eb08ec7171c0ae8391003a3e823acc3410eb21d8655189c915f22cbc15286630baa1d8451081e1207e1a841ac834f04763884828476195f2198c4e48aa30eba2f2c7d3475d8baa0a947894759868205741a88fa106aa0d6411d81d30526075c0e880c10a3e0dec3098df7179219142168d1b1b9a1e0c3e084cd0d4217542ca8b48899b198c3328a5e868323dc1a085c707222cca221c5c70946116c05583bb890234ea1c8c15d1cc20d441aa8ce50a36147c729434193be2adc5a982a516660cd60ae835106aa08ec14981d10a3e06a45e48173085a02245ad8dcc83ab07540dc83030eea055c74841d59aea069471b876503aa2bd44e28a9f09660cd456583c30682041426687630eee)))) (q (q (ReplayFast.packedGroup 6 0x3d4a00cc083010a02cc05a862700312c5633e82171f892c4e58a84eb15dd2ad6558855715692c3e27b8642901b19644064b078286050411b4af7805a056c7f6460f8cfe40ba1c8c60f07212ade16c8e46950b17cc2da4a6989da13c454348f7810e23da51dc19906a128e625a8ee2937f0a2414785b493570d64653499785b60be247bc3ad00592326075811e877302b41dc480d8c1e23da30bc29b0c2d0fa633283e885170a2c2ca47b3863e03fc32747998cfe31f23bac10d00590b7e16e82df00590b8e1718774832f065c0a8477585ca00b225cc67f09720b94327476f8a1e0b1225bc1291ef2137c25b83f88ecb19fc685475d813a116a3a1c11105fd19c639b87be81ef03dc07c864e8a5f05cc09e81748a57157c2e18c128723196c58443038b86092404e81f304e50b161628f2e84971a9432741d786d236820d2c5c30d3105a604982c104e1039607289bf003e13a40728169034a13c427481b90a8e148c3b2850f0a9612542528e9903ae0e7c1ce824b0c9a1904323869908a605dc09884e3056a1e62125c39f069e0a242978d6483af127c1ac83691ea2226484441a58372151c3b2854b092a129425181a51d3206e41b681d7073e191c3258d610d5a0a3c30887990b3105a600f80e502d205ac181824b16550c0e00f84e901ca06e42a381690a4605ac2a584a30a56092e1a2867082d313a40dc85470eca152c24a8169034b14e40ae830302e619046c141698372151c3b2854b093e3a641b6839f073a0d140eb8f0b0c8e1dbc14786ac81cb007c27481a505c23fdc12580e50b8e128c2a58543036e06a41dd81691f4200746604335932e0cea072c01f09d206941258335138a007c0d2833501ca2f2c274824b0f662872072c01f09d2069412580e50cfe0cd45958743003d0cd60d2801f0eba0cd427483910496232219ac4e90722092c5e5833509e21ecc40687751402143c0d98a68901b288c3d9c4c51f651d760d280e5003e13a4125875d139219fc3a1475d803e06945e580e50cfe13a41c8824b05c21d743a1c4e91dbd039600f84e9034a092c0728743165642441f340e5803e0694274824b07220394276856f15f51d8e242842881cb007c0d284e90722092c17080e509d23b82125c2e102ba092c67283551f420d4424a801d1eb5092e0ae83551f4228e412581d08e87007c2748ee103490e461708ff71f7a0df477c905b052a1eca0d2c01f09d206942e384a31b3a152c2a1864103521d8c1c8881502d20eee1dd845a872336743208763035206dc31d84a30b8e3eb42938d55211626aa0d2c1a5003e0e443a1880d138a23262b789ca901b13a40d9880c8e8740d40d2801f072213a40d9880d147613c44648743140a143c534c49f1b7d1d0e3a189f894770e4484884f10ade282c8208a5293f70d7c653480d82ba05cc2a58453089232dc4ed47759fa613143de87731db515be32c844d898a30f21c8c4e9089a13a40d9908f0a8e14741c8446189e213b44d743e789e213b455f439189e213b455c41a5803e40d41f38775034a05ac2b78a20834b11844fd849f1e160694326864113b6111c34c41a5834a0e42230c461101928e67fd81a90a891dd600f84e91c9235d41f3801f09d2213c0d987651d2241243ba43e7a06a007c51c83e714662acc82f815d16550f9e4fd849f1476193446083e6947727ec24f903d07cd26ae1a88fa113560d5251cc01f09d23c6250ac67b0b2928366eb8bce93f713a43ac49e58cb2197c54249dd847620924edc15d0a19275e844854a9357007472948f78cc22c1a406ca7f15662d441af880c904b10b42d5480d93b228cc53f8b4d1f6e2aca3d9c52f0edf42243b0c5430a96149c6f642cd87560fea15cc49d095e39aa0eac5510b4903963b08b32803f03944df81d501ca06e400f880d0572193432086990eea23da15cc30311ed075e0dc836d073e3f740ab834f0512094400e8e99212907560eb86411b3a03940eb86410d320b8416d864705a219340dc801f0eea0ae40ea87b2857315445ed836d073e1ab414e85d10d161e9c3d686c30c3e229c3b584b315ed075e07281b9003e203418181d705720b3441289cb0cb215444c88eb50ede1a244d8844388861e9a412c2b9060626ac32c882520fe2792412c6591d3235ac41249ab944635ac53642cd83720d9c68c42b99d3206e41b689ab069e0e7c31d82b9059a14be00e825083af039440683030372007c0eb87b3060626fc0eac1b90a5e35ac50f81d5144526fe0dc81d986ce3bba0ebc0e51d3206e400f905b06da0d3c1cf823b03a60a24128868b03ae07343d3878720a217443588527058e07624d5ce990372416c1b6834f073e0ae40aa82511a3a0074676480da0d203923d9c9c703aa272a297ca6914da0756615877106b22efa072c01f01ca0b6c170852f03aa23da3a1ca31146a265482789ea8a5f039417082db05a2007c29787431d8a15444ce865f1e7a130461e47438aa2279432f8c9f187a1e9c260876a8a5f03940eac64d11821eca072c1d501ca007c29782f10ec6171c2518a9f165a271432c8a1d03c21a2464487a9020a18c414e87428a5f07540728ff7003e1d8c29789cb101a196434487a70f4a1dcc3c38ca30b8e128c76e8e13136226ac4e1452f803e03940ea876305e23fdc297865920fe1964412c689104a128c2e387a70f4a) (q (ReplayFast.packedGroup 6 0x16f46ba5049a02a086c119504783660d0281fc0b5015208d481f8236a08b021c0428d8c86af021c042808306ae19342864c898b963222821c0110046410a13fc0d704fd410e15f81fe9a1b171c686503f83de0b3a81ec2bf0c5540be2e18d96a03f191c3258592a00736642db4ffb8b963ce274dc08501060df474d4eb3816e02d404380851d653fde10b85990c960c6a45bc085010622da7f3c0870102127c22d43d58b960f52613c1ef0e851dee76d8c3d0ef618d46134fe3928a252460e89409fb33e7476d4fd184d20a341aa819101891dc62ea86590d0a1dc46aa87ac9f9b00b40b18fec9f8310d428d85068563173c15882c1211210d422d4fb9810a021c6c84fb58a3615227d7cb6d1f5e2eaa7d9c265208e15e27c0c40b081e3e026dac4f31b693ec634b86309f033e045d34faf88162e9a5c9c0d1019e2e4a7d3cd610b2934de32f8d371e8131b60ae8c6c9f0f0afc5ec4f858372151a473c24911cd347e68f85729f032e8c0288f209eff10445d14b97850a09e45cb4f7b84f2082a7b0c4e90a9537f60df8dfc9eb706b47a9c5250a8d1276290849d0a852a1631e869715093cbe67687aa9e53197c6464f278a6a36c226ec6970c52353c692863b0c7e3304062848709b93c8632986e2831318ec31f818d03121382643c331190d3c66320879c9a4b18ec31f805f00c6138a1f6c69707d92236670862887db12a4692888d07d93c262558f07837a152a77ad055067531762e185650b69308e6248c23060e3172733c5570ba6399a778c3451b9d355614e8d549ddf085c2ff85650cea1652761c38d0ba23b0a771c1db196915fe0f985cd0afd107e20f8f6896b72d6c0164ce189123382770c43d17913b7e33b85370d5d28ee0c98a3a982f194c60b4ecf8cfe04a42714ec99dba13c47ce41018baa169a029c5c304920d4c1a7864b0202014c2dc46138912184a249c469092516162e585849d8f128c22b4ec18bda371a723c4390779390e1cc861109121aba1fec47907f9337666e86ae97ff150c0738546907735cc311481b91ba206c0f0883a8c270a6c309424d8c0609342da470f8712067223fc41d07b90f961d3846b07c90ffe03e807b17fd09fe0e382550e1d028e13f80a28767171c2e08e42861f11fc1d983fe80b316fc723405780ae016418740a397a6028a284c51d0a113ad60eb8bcf1aca0e6a758cca90a893abe09481509d273a4c3198fb09d273ca43434e91836237f2746c05103fd3a1e16f802d02160be2731c56707e61662097c3290cf20b647318373063a04bc1ce4ab78caa2ada73cc5c11ae939c62ed88d51a5e1dcc1ac87931d9139be33e8e6d8aca16522f8cc3f0be216ca118c217046134be60e8d2f11a9398e1928cf89cc30c946d74d558aa21ddc3c18d550ae926ae2ea89ab073e0a747e54ce399c6169272fc05111ed395e02f8fed01f600b2673c3510c820d4c04286990b82173c6734d29830e020c0738d288927035c249406b80aa01aa724c085052203121f1c46b074e0f8a723c55f0b6938862f7862a9c3317bc2da4df3819e01a26f8c565173137be0ae864d06a11a9e323864502ba1a9c6fb4ddd840e163201ec473038a00f26eac6451bed300e2e38c029b8312cc26a4c79880e31e26d0c34302a1360e0ed88d49ae7398c3434d6b8abe16fc8014d55a0a2076c11d826e9a6319f47844d0b80c601842cb4c63973209247cf4b998b86377253bc5c718c5296e04e8dc083fb173c0fe40d9833203623d1c5c11d9d1e5e02b8796883f19bc20f403d8b121e8c01e48c982f22322160c2c10562031242bc66d0d560a6c5f748538b9e35d2071cd0b01c50dd633a860b0d59038e0718a4306ea29dc2a343758a02355453f40e3868629dc07184f71d15038e52d8d3101c614ec5cc8a7710ae214c1ba8d6a973329dc42b885317320dd61bb837521112e661d08dc50d61038e53b8a5b1a62215c4298d7301c60e842a382b5173135ce53b85270a8d35ae33a86ad0d5e0e843058b998a5235ca071c37719ba038c36d4a5b9e0629fc6988a431aaa2e642548a4d18e229dc2778a5a97333c0c53f8a431aaa29dc5cc87950f521a1c32e8a5b9d16296a5cccf0314fe290c6aa8d31091629f464e89a114ee151c745852914b61b6c03a8a4d09de2e626aacd31091613a429d84f714b6197434287ad0d86128c53e8c9d1342173c34c863b0d56174430e4d3194ee342c2a44d058a52152253bc85710a629dc68586ab0d5e062c14d8d0514fe34c428085429a63039c69f4d05926229dc68586af0d560a6c6988a4306b2066c42b88531bda11f4304854309d23412698ca771a163f525cccb99195d346632a8cae9a231ab414a8fdb06a604040b24d059f6a37c2677c1c119b929de6778a7d14ee34143588d0b8a3a299a682c85710a617ec2fe8ded126133be3368a7f19de290c32b863b03361a1c3d8874717fa32bc4d04c8d9bde1a1a53bc3590cda29fc6778a430cea29dc33b819b191a37bc6834cef837224c2676c5fb1be533861478e7899bb0ddc1ba80c4992314742a44c8d89da296a644c55d1d5d321e03a812909f6053a63ec0af0162184a62fc0bf0182184a62dc081010e117261bc083010e14325fccbdf17f130c6095864298270b2c1184bbf8cfa085c095831e86470c7410f832296b70b8c3cc4b4f82460c7a313c3f50bee) (ReplayFast.packedGroup 6 0x6f467686ab0c763672052c0a51eea2d4e0d9891c961f378448e40a589460292446c3831df102962e386291c6e28cc28785d1111a13a40528afb8a3a2872052c0a5146922362e38833106e223257ac54f0b152236446854a95e7173415d8f4680970f5c025845a95e3078478d4ab995722d242f28b4c957317542ed8b468d672d2c5a985d316a1031e03c8055018e3cda2ddc5570bca1632298c0c50a62181428585070c8a1924359834b0b752ade2dc85b3052a185254aceb90c392236446863094cb013c1eb4a3f82ba3e824ebc6730d1d0a5e14b821a839306441c340a38392028a348c2f70c8e1a424b1c5db1f9523a61b688d187363f52454cd730c39227e0f08e2c8a7342343248e1c877335f46c643b387661a5c29c889f05360664354817301060ee4844871e8773020c0cc83b921122f821d9c539113e0ecc34c4617858e0e8a29cc17300c6017c35481990912057429c88a9161e145c35484891ab638cc30b48a989ee349244fce8f1b35227633a852710cb18243554585879e1612424c65b1a710e6e1ce839b19c21ab21fbc3b707ed2116013802b07aa0f5a086c115021a0f7a3ccc04f1b251de62ea90508eab19d4357463582e6011c0b840f981f23b62319c2d9156e3e922fcc0f502c917de07a818702c917d62e08f2c8b0318ec65744e39f3a15ea20bc56d21190fce19e87428653170c1248272863f2c7c7748b1883f704540fd43198bde1ab2117cf4119e63b320dbc5c917d504ae2f98d94809b0b64194811305f5011602680450f56197432f8a550cae0df4356406f857a08ca026c65d0cb6197c32c865711a22bec5368b2711a604a427b8217195a0cc47bc84e30eca0c6429083f305c601bc021815117ba08ba021c04d0086053a022c65d0cb6197c32c8657036e234457d8a6d164e234c09580450bda2cb418f86530aba40545b48051042e07ac7318b5a863f19645118b1f0cb218d476289cb062f0afc2e48d5e808b196432f8a6d06621964598865b164e197c5368217008a2c7c32e8afb0ba2195c18b85991fee19242b28613165a3b2c27484f30d16110c56843178cb2196c593865f14da085c32e8afb008a2c7c31983d907e22b4427883c30ae61de43b987550f26105c30f80651a79011632c865b164e197c536821711a6197457d88d10cae1574731831705c607e411a80450b010c5e32c865d15f6197c3b28a6c8257197c32c8a6d064e196432d8b27062e2cc42fb85f90cbe29b4469865d15f6234432b82d9042e0c6c18f8e63025636b48398c12862f197c32c8a6d05b21954469865b164e197457d88d1062e159430787990bea41cc66545f58cbe19641938a6c862f186432f865914da234c32d8b270cba2bec4688c7d05b204a427b83290eca385c2c88d9b09bd06de6c081b70bea0c5c453479b83de419a0fdc1fb038d0c5e304860b0cbe1e6c18b8849108a41d452385231b560fc427984df032a36b465488e8862f182c304879b10ca148c6d58385062e220c44380c509ee2ffa18bc65707e213cc26f8ecb062e39a2432c5d10c1618243cd88650cba2ae41be865d113e227432b86330d5e14a406288a90d161eb4361861f053a0a944de82171cf601cc57882331043076c41048a989d2197444e889f19523c1c06248658cba197c454865f0a4636ac4eb8ed7070a21944b18a8893af36ac2918849108a291c51f84f306ee33bc75848e9837a36fa45cc48b0a891e6e32e865f0f362bd453388b58a463d623cdc6090c16197c3cd88b511722f6c51f48b99b56148c76b838510ca218445c8de1127922e64308865211122d63cd86090c16197432f88a994aa227444f8a9506e63b5c29480c5115207041ce48a98cba197c1958a548f37182430585d10cba197c32b86330f361abc6d5852914aa227444f82e1018a22a434584e9037a275a454c7a70f0e23a42d3479b8d520d643cd8543115215223cdc3590ba2197c319848b0c3a1e4c3cd87870e8e169c11d8fe10ba2122c30e87930ee60df41c08849108a267406286ef1dba037c13885cd14c522a627488a8836f360432e865b0cbe22e45328af30a4636ac76b835905362a740db861108fa22d456484f10a9222a60cd88a8916b36ac1c2852312c506de32d865f14ca197457985231b560e1445a88b91e5e12bc0db4d818cba196c32f85ff0c0e181445c8a65116a2bcc2918dab070a031425281b78a9206dc4b54c0d810e018414c8d809813021c2408e7684af095c6068c0904aa302a699c49f08bd072e03081ca84bb097469982eca12f174c30e50958ba201621e5c5bf049e0f2c6d350938b8609242dc508d887a36a23aec5cf0eb939ee2e681f31e71313623381850ead310e14d8e7a9883172c6ba425784ae313412c8c4284af096c12b8c40a1170a3c31282ce9c970e6430a84830b710bf621b873c838f0b6c17e400b838e002a0e5c1cb1c95396614a85968ddf03a43774d3f8d520ee2690c30704111cf62e08dc68e171cf438546ef851e34fa105c0cd00d1047e0ca812c801709dc72c40098012002c08f86ef04150836690820c9c970ec47255087813e116a6d8c5271b6141fe5d88ba70b122e32832d04304e53c860258f20a0c70eb41eb4e6d8bda39b282fc35503220d3a82ac1ad0a89413e0d68546a04b076c1844bbd8cc64092205c40b177941362d8845aa097))) (q (q (ReplayFast.packedGroup 6 0x224441f80bd00c60184435888b0aba3c1428b85970cea13f42e88ba5113121ae32f806100ba34dc0ed82330df20a7444788618ba60f1242fc5d12045217619e881e8fe70a743f7c09d0b9e09d20a1c14311c91f7e19e80b88d3f07dc11a469589fe1a5205cc0b909fe02e434ac06300ba3f5a2efc111029914be16d907a81731a7c05c87df0d2902e634f8695020a02e478580010176018402f805d0036003c00e881f022e0544274888309ee21fc32e8d0305a20b4c0ae883f0a5e0d542ef809d1c3a09423efc111181d1a7e0d98c0e8d2b017c02e814c8c871fcc68387a70ee6076c0fb88d50fdd13f627884ed10fd02e678b80b889a7153c1f0857310da1e1205cc695017602e478183870002134c41f44f98b923a5a269c06100be308a05ec0bd10f2134c28e886089a72bd442e41f18bea192470340bd90e2217405e885f09e613e205ec1f110e213f443a86590d121e94651864310e21f7c287886109a621ac43886190d3602f405d806300c2342c6ea8d8e89a7186434d80bd0176017c2c385db0c2a1a7c2698c2c8d3f018c6454643999a190c34f44fd8c321a6c42e80bd0176401c27e886b0c2a176c64b46438ba2342c43541f189d2217402e849f03e113e642e806300be396c321850f18f213e443a4c798a2e383c435487190e221742548c7909fe217263cc05d03e12fde32684bd17e7093c1aa48e98b86382c70a484386da3fac474460d8cba197c421440b88162fdc63c8c82829f017402f814e881718342058bf298fb33145e64c778bae123430e45638ca6158c6424c6586fa0c62628c4f720a918a634b8628980301e403f8c009877020c6558c270bf127e632e89f896b7183c5ad4c278c9e12f625e84bb0059306e2e78d32982f1abc2a386610a85304e1be8fbd1f061ab25ffc6870f4e1e1c1e282550b4d1eee32d8e66860f424c2418b98850709243dd412183020c1c0908282978702145e14beb86da0d3a5d2cc9f194a3b325a9cc7f18a2168c63b4b0f896a138221fc43f0a37146c28546b395721aca1cdc36d073d0c9676b8373064a0e6a57dc4a30c62116c06e819e94c3092402c4a358c8e192c2ca419f88b6067c22b4a3389163242518c07509f63aba37ec5ff1b8d1ad635a86fd03c928be0f982bf202638ac2288274944f0e3c6a48d4683e3018c214885c83cf079c0f8802c943b14647b74a118ba2047e14e862a81fb03f408f4a058bfe39424fcc65f0cb22982330c0e7182516ee33085ba85070a0c690473986da3faa2f8c5bd0be1007e2b8801e84ef09dc39c42198b9e08624f5c0e92115265619e8c268c271aa430945698b8e3b1a126c5690499247627b8f5a91c713fc78448378cf6398a41ac5bd1c3120360308e488bef1a6c4064019804a00621c8c6830721059e0b385f6906716fc6d348318cee3c9a3e7c5bd1d810ffe03c83fe8f670dfc688475385ca1eca3a8c0871f851bc623490608ddb032c69646e1a01241da13bcf0d1dcd09b613b826c8033004400c43918cb20e42299c5330f9d18be2e2862e87bb33141ee845a8c47064472945df8c8a1bb22eec5cb093e0f3c22b44f58542177c30f44b78ba23f3a248c29d0916188a215c32b11a10d362e7834d1e6a393a20dc42b1aa210a220cc1051bfd029648e80a509e910564718e08831f19e47df82e106fa063a1d1c42d093e115a052c0a507462bec51a43c59cca1a1a1d1c0a50a1e3d441ac869b143a0e8c1e289f905c2370a1d1c0a50a3e146c419883707460ad484243c5923a41ec50e43a3882a0e7a1b7c5db194d03962b880e484330f3c60d40a5814a28c41e28a35106620dc57a8a0506de284427b85430a8e413c24a819b037e42244fc8219145e12dc2ed849113d508664fc8d85146613c477d8cf713d61ec47bc82190e8e19346ef875086df0f141b783a313f2370c51a8663083202945188a950bb628bc20d8a3309df14046c2441b814a28c41e28a3506de0e8c4fc8dc30832198c54a85db145e178c2f08af5140a20c441a85dd1ea21eb428987530d863274311899505521b8473d86cd144e13bc60c83c30de2106a57ac4ff1ab922a62808b5e87470f1451a8663083206fc2a384e90a0228cc34287ad0d860d0c0528a3107460a74311436f906620dc45489f9037e0cb42a4836f1c1224721b7c37106de4222454c3331466177450e87ad0d8602945188419193a265461d891c8bbb0f1451a86630bba150c24f8f3114091776274868489eb28cc3288caf1aea172c0728a2689ab194c78e43c5906620dc1e28a3317de215c26a83812111135645483c5146613d45088f690ba213f450284d5078a28cc42b8833106e2c3a26ac89d1fea28bc33383e109aa289c2a783c315ea21b42b944d58b96115c60b845a878b0f1420cc48b16a6152220ac1b912390f1645483c513d619e435585d1014a28c42748ba50d150f1645483c50ba2197c0528a3109d22e9434243c58cbe029451888a909d220c441a87ab1dca28445178d070f5a1e943a986c30ece13fc50283e1082a12cc20c84d50d1a0f140c1861d0c4609f42ee80cf1a2522a62a388a9037e27e2454c5430916029445485430a8e2ffc419883718262fac7b48a3297d720dc4198bff0a8e150c60986ab0cae31945f54c1388fa310a5f5cf8f0a8d22a65188bef0d5e1ac451986570ba222a25f0cf75035a) (ReplayFast.packedGroup 6 0x34a4229817282cf06447f7404386da3fac0d08339008619dc468404386da3fac16d83250d2a1b7c19c8cd11c7a37e47f2899704ce010c0e68289035606ec0858167005a094422085309a5b3fac684c2c71a110c6618c8d2d00be2532696c36d17ef0d0c704405f8a3a017a000c00117ed2f0e0008bc29877000461d4c278002309a25ec0010979210e0008842982f000460b4b5b80022d6a2b1c0010ac5079e00081e68a630004298466180021982311c0010c451056000841491a300044684be180022f821a6c001069934ae0008d6e877300041dc43cb80020f2a604c00118112116000884481f3000407c4d29800237821efc00107bd34960009082821b00040864633800218ca095c001025534860008d2a9a27000472f46ef80021bba621c001188534460008fd0856300041584d0b80023f32684c0011ae133760008cdc9a0f00047fc43ed80020fb2160c0010581340e0008eb499e700047434ced800233b257bc00115ed23de00088f683af00040eb4cef800237d216fc00105bd338600090888573000415c42e380020b8a3a8c0010ea1330e0009072998300047274cad80023fb21eac00107a932ae0008ed2995300046b24c858002394a641c0011cd52f760008bdc856700041594c3f800237b25e2c0011b951c06000870091bf00046cd48578002367a41fc0011981031600080c48eff0004654402d800200b23bac7870efd151600085448633000418c87751d46253428e8be0906b076c41f431990ae1dd474a8001178a367446f86410c7618f4072905b1f5a36c418c8835018a0d2c6724bc58002147435385331be915162918dab0f5613dc1c08ced095e06f42a248578eea30fc56347e78a3a3d623bac77515161f9c49c865118f11dd642b895510ae1f9c3288bc5195e253448089150a3a1dd41528bef1eb20d646c38926978b40ec3f348578fce194463c8856910f147477048578ca22b1c28e88c11dc214cc65788570c9a07423f3c88712722f146d5838106fe0d64291888712ae3d6400087e71906249a443c001178a40242918dab1eb20d641bf8381110e2a245678a47190742242a4819b1e512f165e28c8312963214259894d12ae255449c89530a3a197427685511eb21a1449387ad0f623cf43618747122a34644808a3397fa32740cd8a32994b33fc48a4c858b821a6431f894d0a3a381a641c001178a31e431f86970c8218ec3ce905b1fb642243b084e91906007c23b809d11820eea3b0c0010ec1320e0009089036611dc29380c51a1202540bb845b14cb10ec5324c79995e333c0724bc5929e2b1c28e85330d4e05744608ee1178a1aac3268cb1052a074263ac333148930fe000851d1d3e2f82616ccc50b3905d6000809d11ca3cac52d8d2902e9303e11d829d07a510ae33c842a9807000433a889d19b92bd6280875893db067c04f80171985237e25185c7013a1d7415f8c3f1d1234ea215c00106e610aa44cc1db07e522562e7809d04e522463618d550c3d1b9e0008db10dce3a12447c5c920790c9600086790649222e00086751dca227435785d1053639f46f04889800238740b18e07087a16f41a583b90b6e366c25388838122116a43fc2491f3e424a43ccdef13b521d632689da90bb26fc06e82ce907f0cf4665404b8096336a40fc81f0696387240fc5c1087a42342db85651ab51f7e70386490fbd1ffe3c990228fbf10f4846834b0a151ebe6628dd08eeb24540f0894e8d3f000428e8e9f182e07ea321c10b0a79177e2ff8df083f71474355401d83f6007229ec00113d9053e00081e920e615ac61340b984764252030c5bd1c41017e7ea863b0c8a141c601869880bb14742a3401d80022f1c6fb82470979006e00081150ee9000605c8001068a1f7c000400f8aae14f2000c0b90686018402e8235000207dc43a40018002217405c82bb0686018402e8235001e00740ff80b90686177c3ff40018172000400d83390f5d006e00d885d0172018402e800f003a0aec1a181ff0469006e00086430172017c02e801b001e0d0c6d0814f0362045a321c0b900c2017419c869e800320fc40f84f7107e02e430681a10001183619c8063837e0e72000c4e9107e190c30680b906720d6466581db000222640fb8c1911bd000603180610002165c2e88d0e8003000442e88790171190e05c83390bbe3984698864290f3222c1648dc9112120fe42e80b900c20174007801d107e0aec11a81ff10eb3c44714481f81720ce440f48718a1e31d2435c5c11d2d21860dc8f0e90bb02e41a18ffc907f0d0c05c41a38a1e3e120d0c339132e04f47f240a1834602840d0481f89fe1eba2efc0b900be01740d885de8fbf14043d7c0b900be01740df81508d2b0b6c5f544fd83b61be20f9c5d3204502ee2238506817302e419880ba817b196c43040bb8172000434a80bb068e225205dc0b90d2a217427e80010d2a20fc05d805d003a1f7c05e81f3057e412205ec4fd0d2a000441f80bd0fbe128c71540bd81721a54000883f09fa1f7c05e80bb003a0a7411386f90f5e0944325881f0e820e341ac834e903f1a54000883f09fa1f7c3d7854d05a6197c404c72b0ed61f962618cf08fbf00044448d3719fe076c3f28809057e1fba27ec0010d2a20fc32f87df103e0b4c27e888919fe340440481050fca145e0d988e489fb1f7c34a881f0002)) (q (ReplayFast.packedGroup 6 0x19d4613859302ca182c1c08bce89e70e0451d875485bf0cf416f853c832307240c882151cb112ae2798f8519d2149429084ab0efe075c15a8d428ce319c419d4df58ace0fac1e484bb1c8d379e4be8db58baa2e920b3c167071914f667980270a79137e26f8db49b5b13cc6924643867a190c4cb4da1867a06fc30686db032a3682089c1f5022638926a5c4ff1a951eae276895c8a4706fc84744df8932137c29146f7837e403a291cdab1bce1eaa26fc4ab07e236ac29187ab09e61bdc26f4afd89da2bf252ec65d0cbe297259cc5d5167132b60a980f302a130a60b08a2f0a16193451d4a2f82c214320afc0290026341c656824302be0312391c0ab0a15138633b80c51b5a14dc27042ff9dbe33b439141158cb628ba00dc11503ea07a400d4099813230a208ac2f705fe045416f401b80360b7c17c41c985b6332c5e781c919ad2f3e16d8ccb1bae0d3a52cc0bf04a20dac5e74a2f8cba197c52c49e58b9228ba1a4c51d0691229e45389e486930d2435743f383ee0fca6f7c6590d4137b6287848b1c3537860ed8ffa9bbf3d7c7fd4191979e335c0c8906c941b02fc1b58a0c8ea30d0c15d8eba8dc3276c3a886e08a5f24fc2978a9a9b9717a405340f9867a195416d8ccb132e07a40fa80f88ac324b40b58a62879b15841e646958c9e03fc6e543cd879a3952160c2c103820e7a29ac6950a4e14d26eac55d1e0a0eac7e2431184720c441194dcb86fa0c8a2fec3830bfa3be26e4c3cf0e89370e1988c17837e305a6dfc1f720cd369e0fb8cca9b3f07e40f5802c9b37194c2af84b89b330c3c22c4d95894e125c0624d8d859238aa1c2c679070a14a43574d818ba23be26bec2bf061112b61b38f7c8937126c25680c49ae70e0c0624d71848e09ba6b7c37906f6031257dc5c715f535962768aba9abf171c7b64d5d88f20fda6aac19b1e961a82698c1bd1885349629185348d2b13fc1b9877f0d29305e1b3839c9743152c2a3851f0efd2e6633e821706622d3c32a804d0c652d3e1728b4e8ec313fc3b083730efd2b2e1be8c66951b0d6463346098c161824062406f80e601ba298c367065631620c7c67906fa14c40c7487989763812438c2172021083e10781e9046901360fa804c90833b3477b89de869b128c3f7875d1e56014483141a3866e265c16d8cd103d207d432a80f981f2042c69241698476040200ec1691082007400c834d151a21c443c801f09d2068a546c9b71f12281a438c34d003a05a4420887110f324547c4890090e32a3421e8ee110e221e2546ca011f1226c21a6c86b06322e843d38841069a0062525cfc1116e0b6c668833719ae058468186178382185a301c7a519461e9c3c38779206e0cea1a6c2db0ee641a466881db1d42254a0d1c1b90cb2068c2a583590916350c14e883a82d305a44aa8169063200745d087ad108200641a685cf182e254a1a6c7ad0d86170c1a68a4b0d310d361248e410b8637c481785d10c02180c6cc861f03ae10ec14e834f069a0d4a525c2490c8218f41a7830717320da430a4169803a210432c80191496293c0b48ae50aa230f426084c50b9e3a5c79e8a069497007400c81b9135605a4565895182ba36ea0b4ce990b86092434c81690c8218f41a7830703ad221613f861c90c30d0c75d48419492007432c80191082280c1698d01020a253c4308ac69083006416d9031129d059e1ac852e803b006418c8adb14a6197c00e8a0b05a633fc4dd8e931a02076c15d830915d2132c61e401d86320b6c32a8adb00322e843d387730d321704574906f1d41006600c8939003a00640b389551a8e1ec43a3835f194e17442ed85d513be0a9448089511be2254a3f9cdf1054a26ca0b3cd3100331fcc5258841003a0c64442815d0cbe351c3d3878700322a444f88f89134a059c1ac887906a610b411d82491b9a2a3a0b3cd470f4a328c6538c1d067617445468df1151d00663d28ca30f4e1e1c395815d00322f542878df7178e2f24326823b085a41ec40a8dcd0316059c31a8105000232f667880a4910b2a246a387a50e66328c32f835f1d9a2f5423a8acd140222142688d370d820fa47ff8a27055205e478047f38fe6210400e8a891a8e2b343d28ca31d9a17441af87b10e8e197c268833b15922b2c6f888d11361292e420801d14962a2a616c5d103b608ba525c35f15ae2b1c0b58abb09da2e943dc85d50a1e3b8456a4841803a0c6456d8ba10f4e1cac4208a0b19fe33c44dd81051bfe2b42420c7f315a100764938a49149e0c645298a47003a26643f98f8913c11fce0ae8c2c803b294c32c8841149600744f08e93078a076c3f9401d82ba0b6c297801d03322052525c5d10bb617545258df1149917b62f68cbc9aa3171c6af4b0f8a322c3a6a4c50f1ee934f615d8d429a7717540ea4d398aca4232698c31912b130b608881b302e1305e2ea8890982711240bb441583723a6420a8f848347068c7a84ba18d0e351c32f8a5291a30a944ef48658c02180c06247d780662e823dbcc2d1b8d0e86170819306a10dce294904e865b0dcc3db832d0dde0e8236fc67510851a5678380c48a6b305c3554531829e3e8a15ec2af057a0312273c1570581124633c8c1288a719dc29a886486eb124479543259e8233c40ed81050375099e1c18374837723943eb87ee8343065427340b3816602fc06081910316) (ReplayFast.packedGroup 6 0x25e44b489051466156a260cfd909820cf449d458f85e2068a2b4cd190345156e6f389788ab340d40d142819ba607546e68281202d13260d98eea834737ec0d143418cbe1a1c3d2873305a6015c3d887470f5a1b0c3d387191c4e2ff481182a5193a03542ec85d711ee1b020d1c1a3068213242768a0e8993197c2264341899209dc84887aa84ef13c46b241a3860a068c13b89190cbe1a1c3d387870f5a3f646e983bf06820d2448f89170a3a1f342e78699112218ec80e43418f0e197c25185c70ad210b40ea85d10c5a0a746a6819b06823b2448a42779496197c34387a70e5633c469b82d304ee15644bc8db5098625f448280ef038e19d435f45598cbe1a1c3d887470f4a328c75184a30b8e21044b4897d0a3a2f8213bc65f14961a1c3d3872b19e234dc01d87a50e660b4c02b8253020e130c3f88f3d0ab2156c35a41a384ee163c0d9865f060a1a1c3d887470f4a328c3d686c31116264c50c89cd1452068c0f98938939b128c2e38c91108228b2445c82d139a28a40d180bd144a222c50c49cda08e168615f834c84ef197c18286870f4e1cac6788105149606cc3d887470f5a1b0c38c8277064a130c2d08f3c9273324474f848b111632744e645a19e1e05dc58d85a1138109de32f83050d0e1e9c3958cf1020a292c16987b10e8e1e946518ea30946171c42084c301de06cc7878b1f04ee2c5a3e6c65f0d0e1ec43a387ad0d8623ec3e68bfd20460a9452e8c9c8b43022481182a50b42098208dc35d02360c321d7c787075d1f4e695862c860b24e41828631867a369a054c0a9016a0b3a182c9390c62197c34387a70e56372418285cb0fa63ce2182c65f0d0e1e943b387ad0efa0c1249dc5510ee61dac75082d120a524e649c8631127d24e62a889390c62197c3438cb50f4e24ec0ed865f09661dac168833d05ed24e6318893893df147477249398cbe1a1c3d3893f187a132c49c49d18cbe1a1c4e887a492733cfc4894305927224ec1828940934f00ac15f81e70b9235c2318cdfb0c6206cc32f909114d21a143d38773134e007476e8f0f1535269e0d986311eea3a8c25185c702ee05c404a8193107d18c608281110cbe1a1c3d3872b0c6233c44d389f709da007a318c65f0e561e1c67889f713e613b4318477b987a1dec32c89ee934f27cc4d39041152d132632f86870f4e1cac2648cf094eb22dc3cc44c9899230f225fc6870f4e1e1c2a88c3d097e32d252ec38d01aa17642eb88f786ba1bd2445c51d11151f7679588f70eb90dd61ba87ee8bcf0efc0828e0c891f08ec44a43638cbe1f743f08941127225247f190970bce31dc7e98363091e029a3e9c1db1e82244a321c3490fa6190a52dcb9b195d292e64f87a50cbe2746169820e9337249c00f8a48860b12cc32f83048c6341742a884bf1fb1163e64f87a70f0e197c2c7449b893618c22c7d05d0aa23f6425f801e860b155c07783e10b1e0c1434648458aa221122f3c5570bce3772468ca5719fe266a422c4bf1db502f63dd8c0f01791ece4bc890b113e247a321c6771b59057e16d8642804300840af43a186f60e823ccc6771a49005601180148c8f10047c043d5879a0f5207cc64701f114962928c50862b0c6456d407b80f6300207ec31501f918ce32a86328ccf02046884603916e340a297c0bf0f650f2e04283ca802b0054422435786ae342a279cfeb1cad138e7f58d06801f199c00744df9d4212fe1df81db075d0fae5378cff13410ebe44a89dd14b50d26489891f1b6a248a0d1ca2d13ce28a46da89f683233184634840318dd059e2e7809717d9006e68c801a8227417c7b940f98c9a0d24284401b99120bc40b38113067a006c07c8a5d075e0b6c665903303b606444bc81a300390ebe57e8a5d09da131461e8b0a841f154461e84c10c71068e1e184e28037006c0b3c327199622dc1938cf903d20b6433e8217169e01345e5865517320f7c61d8fa0821b13c42768ac48037083c00d801d021a059c089c8b702260b7c015802905b641a452c8fa102ca12ec525416783460cf44fc88b705b6190c66581c9206600a40ed8cd7017e059425d84f10d0a1eb43d287b10d86328c3a384390a0e143c7e989311832059a0d1c9f9067a0b6c665903303b613c434287a70ee6261c750897c82cf273c1d78aa6821b006c00e820f116e068c278810d19ee1e9c3b981670ac2007c76e893082cf33dc3d887470cb2059c00f8603121223444a143af974a32720b3ccf70f621d1c0b389cf11a22a9a086c10d14ea007c49b410d8cbe1a143d38773021a007c76e8986821b197c34287b10e8e2744086897c841f19d432a88b705b613cc19e86432066332c01580170ace335c3278c271941071e3d887470f5a1b0c1528ec3204503e645b80f880e70b6c32a8d930f3207d40e3401b803619f410b9071064e01d40268b4f041e00b4291903e80372f3c039807502220cf481986470c963a9400d83eb0792407c7f8847d0849059e6158db506b214ba086caad054a059c58f4073979e19d432a88b705b6416c44e84df1fb6074461f8ce1018a01cc672809502b605dc086864f097e0ed41d78424979f064419b88b705b6332c4cb864319ae28340858df502c922164428100974b277c30d8ba48a7b0e041bf8c8283230b6c45b833d0c86332c0158029002e159c1f5819105b6332c66b88b70caa))))) (q (q (q (ReplayFast.packedGroup 6 0x6c11c8235056a086a097c655116e0b6c613404983ee06fc0f781e903ea010c19c8ebb0c1a012407e8cd505ea042c09781ed1d2e113c2a486130d7904be19c86830c1a03f40858ebb056a185c00d8655025e00741b6868107320eb42058699088e12fc5a98407089904be19c860d025e0dc41cc83f71a421af21fbcd8b08b233cc21980c4875b0edc66383f683db344c1d681ed07ad03f617c80fd02990f0621883c0897f2fd45eb85a317f512765ef8f48889b322c64085a318a5110e2ea8a9488272f9c6498c6e87e7198c70143c1997e2bb2021c04307820e8c306833907e632241ac8965131a25ec25985d50cc61a8449d87bc87e70ce41f5c6b307b70e6463943c193120e8e19c8ebb0666140434882291b410c161ed8ae885f719bc19f868e825319fc27b8129161d0b5e3b48686850305744ed851b097a30fc31a420f8ee61e1c76d902b03a904f632c81158baa2ffa07cc3191415015e3f783d31e561d740e6808500a20eb457b40218042015c498802100ae038c07c8eb714fa3eec540885110aa290c6a387ad0f621b0c3a381151342408c1528c9d17fa178c2f0820e822b015c0108a670366254207cc057004229bc08a8057004206cc05283eb013a05cc0ae8a6680af37ec010805701f213dc09e8a630a3236f44968e1b03660444609413d8042015c07c84f714ea045449b892b1b7a10b46a387a70f0e3ccc00d892e822b265407240f98042045449685510042015c08a80f913f20c1207cc551125603e414082d7029213a409e882105f50b5e28e869f1ede150c32b849f187a0f0c00e42818a3a01748478f7509d20074221868a822b008402b81b3022204547878a62822b045402bc02100ae158402b802113ce295c32e86870f4e1eb43c386c314c624b40d98951133e0a04787815d020a340431b82d1102a0d544ee8c2885032134520851d19222f842458c9d14e1083e06a83490d81015e010805709ee083c4958a1d0e121e64140891119fe23f2140c5cf126624dc2b78770841f13dc0d98e8b01ca173c25f809d11ca1964082877b07860efc6998a5280af008410780570f4e1dcc76d83bf098a0f0c3a2899a82db05b404f84a50a95083e01083f3041e1974494420f80420fcc2e782530aa21a1c61e8cb50f4e1e941df803f0f0e0f0c1e0820f12221f5449382d707460a021f9c1b3097e027432e817302ba29521b1c4a91c01045608a8551113232d21a4c17b0de9068e0ed8e92822b006c08a40578d0e197446889e2804337ec01081a312ee00840d180570cbe1a1c3d3877300360cf44bf8d831995068e81a805780ae008405281a312ee0d0667f890883470b4c32f8d01020a06cc78780e51631015e68c84d50042068c4a189770cbe1a1c3d380a505a634040838d3703be1fdc3fc87a50e66015c65187730076076c0b384cb0ae604744b6855312fe1ae43818341130e3b3477e8cd8868303e433a889d1fb614cc06241a38042197c34387a70e56145c0828111197900860d18363004212741a483f309ee18c432f86870f4a328c3d387190826409c22683411c4e1f32226c90f0f961e62209c4cf123e1ff43cc841287e70d241f981a309ee06cc745849d00420d8c26785d70cbe1a1c3d28ca3089a409c4e583411445113632f86870f621d1c3d28ca3138e230c59888bf06be277c5138ecd17aa17ac15184c286930d8c24e80210346132432f86870f4a328c27b83490f4e22dc3cc84f9089a13021a4c65f0d0e1e9c27b87b3069219dc3cc81c71d39132681a8363093a00840d185d701ca270450c83411635104e32f86870f621d1c3d2873319461e9c3958cf1020e1fec4c5835f13be289c76683e90bd617a4209449d89aa346424e802106c6068c27b84c90693197c34387a519460d2427cc979204e25f21a4c65f0d0e1e94107844d05a60d22264c5cf0d323c643cc449d834600841b189950cbe1a1c3d887470f4e1cac19284bf0f4a328c514882d204e13dc3cc8a2c80433adc0104273810a020413940218346008426485c70bb100860d184c90b8e13dc27c8f4f0a8a3bac2518a1d1ede190448e82bf093a06f43168bd1102a00840b244c382fa372a1b1c4c30c620d8a261c4c3127e197c2ad8362898740d41b1c1a30b1e190c26185590b9613dc267865f0d0e1e9c3d687a50e561df43618ca31b92251448987e31e821e640ed8f3906c5156632f86870f4e1cac47f893f1ec6244a261c58f03461afc2e584f703663a2c32f86870f4e1cac370855913fa3d0467881db098e130c79e8f3915691b860b58aa08d7f068c27b81b31d16163c321865f0d0e1afc2ac89fd135a33fc55646bf81ca2aa2321c4d50346163c35f865f127e30f4764801d089a132c61286428d7f068c2c784f703663a2c04e865f0d0e1afc554855915591afe7648c3d003a1ad61df8c1a89bf154426f8c3c8baf12d4370458f8b1e171c0d185d70bb313dc77584a3143a3dbc0de89ed0775175e26481a28b1f27940d185c70ad2132427b8eeb094615147b781ad0a1e1484159862d0ba20b144a444c989ee13222a2c5450ad31724042808120ca09c22acc7a519461eb436185d5204237b430e41a39bf6068c32f855909da131461e895c8ab71544182c8351969068e182863103450c162b485590346197c18286870f4e163c260865f0d0e1ec43a387ad0d86) (q (ReplayFast.packedGroup 6 0x5421b9ccff12050d8e16382b50e72031219fc4ff06c50cf601189a6866f159450243278b921b9a18ec3951a590bee3298cce85f33a6425542db91120b0640f87de81bb0374333423585820312029c24900a62f02118c24910fe0d4c631848309cd085614d839e8323102c0a5819081c313dc7b24071a02a08c410b8fcf046a038403841f58cba196c4524153866231c208bc11702a507a6296900c82bf07040954133868606fc27f807517b604ca0a8c1510a8d04ce1b986da825f064c0624073887a17d455b807308fa067a07dc5650f6d03ce30386050189006e28e8c910292150a00cc01b01f622dc16d8019064e085c7b88cf920ce03cc0f481f50c662f2c09982150d2625c200cc01901f619d416d88b70caa0cf468c815f20660f044cb802b0ace0e5c09782fa8443050411c40fb81f6088419f89d6844303ec19f8f03003107461eb8c5a831f338422d40fb85e2074483381e91b7e1e6c16d801b0caa03ec66780e5147e2c7207dc1d1064e063c07d801b07d5063e0e880fb0f36419c0fa88b7044103ee83381f5064e1e6c16d867906fa3efc0c780fb0639074632a8caf05b60be400c905b1bf6006c43580e5163a1a9c7ed81d085f31954657886b00320b6c45b833d02be0be401582fb0a3a21e218dc5c70bde368c6ca87d285b31d8c20d429788260c6210ac8b7097907de27f8534832b062c357416d813a0ca200dc65500360cdc3cd81a50041006e00d81f720ce006c0fb83370df200820a7c67d042e39b2085c42705be0c6200dc2f1003503d61d69044809b00b422083b88037042c10a83ab01ea006c10b867d0caa15943a982d906360d647b8819509d201343b28eef116e332c661814f20e20edc08683830b3a19642e8860110ca34fc69888b9152903d607a810b09d2085416c83ab0caa2f2c02688b71996265c0af81e905f612f40b6867f076e3b3a0b6c0f5042a0b641d58ccb03d201345e5899705f622dc25e81db02be0a5c08584e9087205b4283827707ce04341c1850f21023a820b6c16d093e0f246cc8422870713b42788ac0852f03d410a83ab20f1084e33c838304260c6a07ac6550756085416c810b116e332c4cb81e903ea03d45e5822182be15ac2e08297074a2adc039847d210d03d633c837d1f7e2ecc19180f5039613cc1db84e9044212742138318821708545e5810a877b125455b43918a9e1632085c21505b20eac32a804d116e332c4cb815f03d2042c0c783910cfa3d3410b8c5900360f7c1db8c3b00020d642ce85d11a1e25ca1c8c3370756085402689970216063c66581e903b622dc0af82d90caa0ef47c882fb047615ac5ad83910d0a1e9c38c893d120632644b7440389122ada1dec215009a22dc1d58ccb03d212f44cb810b031e076c0af82d9025219541c886850f4e1dcc1de840312f10ef61c886850f4a328c1de84390a0e143c4be8ccd12e90ef634287a50ece1e9c3b9857511aa41742bd854d077e10e428383bd199e143c1ec8dc11605063e66588b705b219540c744039302414c46a43f78bb6408a1f7c4f70f310ed630e848b041d0eb63248c3687570c9c10a43978ad619d42ff83b70b250ce62228e3485f73e842fc80bf04a2417a13fc27f0c3d011e02780470759006619e8018842b0cdc435802081771a6429d80ba839325741f08974832f26fc1674151832e1b6a00cc01905b61fd2096c15d0976110428640b381863c8a04fc54f0b1621b42ba4073815e02c430a4071851e0b3a00cc3370caa0f0445b82db1a32057c01483ef00320eac1da82f1199e00840e480af017e027c1cb84591b7a141c24f853b01660ff417d8c7103da31cc58985d5162213ac575401987de22dc0af802905b60cdc17883f708060e5c09684bb0a0e3f040398071018a02cc1d28019093e0ce200cccbb066e008466581db0c6222dc0af82db0caa054434080190d660ec46458c97080a31fa0a8c2150b2d02ce5e88bc3069d01c603881bd02a101ce1f788b702be0cdc01482db08060e5c25d8507132e18c468c83c10caa13fc29d8ccf039202bc04f845900e602cc10a8597042a0a3c5834403866e346432a80bf199e07221fbc4f71b7a0e5c51d8ef287df22dc0af80291a320b6c1e08337052e10e40e480bf072d02ce27b85010d01006600c80b2878307d474043ad893e170422f401980322a4c528835f15dd0e8e05f80ad059d0e5e0b2881486730f2421143378a46010a17ac56b05e90c16062877f07de10a217bc1d51f56169217ac43b1b51086e2e98b3883df29ec3434111880631fa059c01d15d62b845778d2f15b1010e08883371c12195434c80b302220cdc4e98e09051a010c74c8617018a14846708d1c8223086c0f783371d76044419b8996822322dc10d860d072e07a4088804285bf12745fc411190d60da41b58ce105be14642a4404988ae38c42054043866e012402189d304521d0a059c1990165012602181b10222012216fc2db1f4229642fc42dd87820c1214bc08708760b7a10dc3371995010e435804281fb392c2da40439bfa010a024c33901fa0e72021c049066e010c1d1860d04363984668823505ba0a5c00d898484370cdc30681bf01fa3aec15a86170ea222dc17a8a0d19ae180c6708fb50bf107b61f38b0d09d62b9a021c04300930ce4665833904523aea021c3390086012417b8daf05ba) (ReplayFast.packedGroup 6 0x43c0724337a12225c2194c2e11bb10b7e4dd81e1141509b666283dd08b9093e170837d1bb1093619e802c846b1704703843d07cd08ae10b8f70812b12bc2e380950775088632c8a9882ab055422d41d181360f4460d41cf8baa0ed2012c011004a07420e1cc371f8203120acc1b31aed042608484a302120f0401080530ae2043e23b81b3208e3a8c2e08699076e043c11086410c7a0e6c04a8a3b025504261e0802100a6042404e8328821304242b88235093e007425280530366006427483c1004217042cf810f02b206440ff81cd088a11240e1856d039e065c127822b05be331471884cd049a044a127cc4f18c2304462b83c704d9056602983c10212056401085c103661a642638b8b17062df409f813107d62db20acc3c102b2008211ac05303663d84084c053021202741e08329004108862e0845b08be29940bb419183fe07346ac41598b822e6c34c41098782008402985710836042421e8eab025a064424a84a504421594127873d02b2147c43242218ae20f0401080530322125421e88a3003a06cc2e083fb0442017455b86491c3d08862e08430832310f42e0804a821306441e0802100320ce4201868b0f5a1b0c245861d0ba2159439e84490b82365c1e0805303660084087817702120e6a0c8c1910eb2014a0c8c3c100a6008419c841b0032100c34587ad0d8615940d984f70322122c24a84a50c3a174439e8e5108921704625817301f6055c406419188360ce427b83c1004217042b8801d0322014c0d9810f078200642b88021049e08d42b285c11b2e0efc1eb8e73074a10ec0ed845b012a217443281571bb608840b8424f8b82365c0d986fd066e0edc21d824f021e00b219cc0190672229c34287a7143e227c4e343398ae2106c00e8053078200842e0868b0f4e1eb43b986c308521d64245861d0ba210cc1df833888670f0c63d4429878215c420d801d0d161eb436180530042170427b842909160ff430e85d1074a10c60d9810f0d320f5c5cd8ba71746052c2038b6c8853014c1e08021083615c400e81b30851064622b8cc5032110a627b8549199e38e45cd814b1f5d106e84880528807271c67f8a1e87cf100c2d943d3887600b2194c25305060ca4113822907a5050e0a4814287a72f9c0178c10878300641b143b782b604240b8423184620a0a1cdc3a51ca2093c016410f821e41620acc5c1087a17d40ac8865156d056621e81590a150d8e02983c1076e014c0728ccf0c760f4c293852906c60e6a1e9ce991a3a3bb424a8cdc87831d441e042b1837202740b981930b9e3a64158850507a6350c149818e87830f04029857107ce13a4674849f09e200721f3c053003e0f0402985c1199e32dc32083e70d161e9c44f841b0a1e2fdc1ac82c11ea2272a20dce991a3a3bb424a81d71c12350c1a8815706390f9e02985c1196e0f045f486850f5a1b0c1f3850f17ee0d647a882c114450fae3eb8b8087cf014c2e08cb719be0f040dc8d1d1dda381c2458495143e20ec30e829d0ba2350c72885b30c4611240b943c19d22014a1dbc2bb073706e41cd43738686274a06ec15d1bee18d400040538032014a039c1c10631014e039802100a603741b98d3703b6083c6f483e686e701cc02983eb0041083e2e082490652026c04b82f501023304271905f0a7a03cc21b85b681bb014c49580731bd20082029c0730042014c1b983b700e6008469b81db041e02ce124830906520bd4040809b1982138c05980dc841f33fc32f86870f621d1c3d287331946083c47f43b78cbe1a1c3d887470f4a328c4898923123e277c76684d1054a174448d8df111f50dce1b989108703076c1e0437380e633fc010892511fa24dc3ed82491a8e3a4c17a87b103b61d1c20d420f921e1f2448584d1076d014e0398021041e0dcc12480531b4a0e041bf84370635106e19483c1013633021b9c0730042083c1248f4f150a190408943418492044a101cea3040508d632c865f06822fa2107c073041e00820e0c5ef1a1901ce00c807306da017c7f5823500e6017c1b9841a80e7106c0e0807313a224da11ac5811faa14bc29485270469106e039892300be245a205c4a1063107063a881c08407173c21e8ccf0c7e18f4283850d0bea064c2f9812b1b2a38420e0c0730382243c02f8902838333fc03980a51d56248c667863b0c8217041b68cd317d63f6c7ea86ad03262f8c2d88ce10382063c22b8203073d0fae6f48916868333fc4d1420f87ce10f457d411584860312039c751071201cc10780191a8e1eb436187a70f0e1dcc08a89091216154475085d5110a40b208acd470f4e1dcc32c8f89014a247c2a881151d41083e00c85c70946083c2e88f76841f128c2e380731a8e1e9c107834101490b6e2e88df082bf10f4849887f0c920b6a039c5c100e61a6431e8cb107d621ac15d892b122e409469b407382be01cc2b2886b0b821a6431f83e707d717d470385d10edd01ce43585c10d361a6431e807307cf0dcc48b415f8b823a8c2518f770ba2057c6a482c482bf06bc0af4029805205921efc3850cf203cc3558ef90a4e35ca1e4c67918c90c9e33c83850bde368c19343c19bb233f418443b98aca21c2193c5fd064e1aaa1dbcd3705a627ec1f489df06be2f5466c85e103063e5c79443ad838e26421d5c5bd0bd90e5e10b907c82a306fc1a1807509fe))) (q (q (ReplayFast.packedGroup 6 0xdb41b480d10282170c1248cdf01f905065a4836d1696370c53c866506b20e245a38ab902270cec3e086c30b063bd413f8442809b058c02640d1930603440514111856a00ec670847681b30d9c1958dce81a3092c59240a39bf6039459b40a1999e0292041cd9710c900f600c80a480770d0c0d880d901a20d0c20a834301b2382415a803d068606c404180a11d3208a40898fa9044a05b40b983d5028205dc09b8fe51e1e0d2c0888699174e2df45d48b8117162e345c78bb1074e1624075803b0145044634b84550b8231e418f8c8b022232520b9c34302b605b60d88415028205c206cc0a1007a0d0c15a81b10106104a01ec1b106860ad401e80839c120664041885681433a640b6403d807a0282068ce0901b20eca050c34318d2121470481991d32342201ec0d101420d0c16383a702e62f9c1128229188a312401e8c7282e706c4704808191be02041d9416d83620d0c2428d0903320e72068c113068631aa050c1b106860e24068806d0d9e1bec05081b1068630e2068c0cd01a230d2089c343010e120468481991c11020e04180b7178903ee2e0819e81e320cc0e640ed869605ca006c00d15da027e6fd8318801b25544548aeb013e2a440218dfb001a007204fc955013e0d641af8a4f18ce2b3204fc09f12aa22a45758893194e3d44513850f033603b457280dd159903b64548aeb0ba20e242cf8cbf1f9e008204fc8a915d6255400e8019001b0c6457686590d0e1e9c04f800d15bd027e18c8aed0cb21a1c3d38ad7140e3e244db8893013e159404e816d03b6166c0828329060e0a0c5ee88e4813f0c6457686590d0e1e9c3c3877315ae281c7c489b709be2b92006cad706322bb45038f89136e1e1c2c3854f001a0b745728c150b4e076c247400d95ae153c18c8aed140e3e244db877302da076c424859b0aee0b4408283bf1bb20de40ba400983be00246fd8aba8013002455e800d135e078407d8e23148900360768abf045e2a1c0898abf148a0bd45618ef106b20b4c1298009157a15c418c8ac50bca2ef42a7888110fa1a842c18d1b0f7a1efc3b5873707520c3418580f1040a081c11e87110e9a00341f181e3013d08be0768abf00122af42b88319158a17945de854f022629141698ecd023f20243de4113801215c418c8ac5177a2af41708333158640a434340fb8ae20c645628009157a153c60a811e81db00242b88319158a2ef455e854f01da2b0c7c489af01f63b8c6be40ed8ae20c6456280ed150e03ec2de8333148a0d7c08989af03c208bc5088d86822735f4616888e81f715c418c8ac501da2a1c0048abd1582176c0a789af01f60a74089861f06521e441ac8c2e829f227c3ff40fb80122af42b88319158a176c18481db045e34bc5228359065103b62b88319158a002455e80ed15860d148258ac11ce2076c0f089af11ce044c18440ed8ae20c6456282eb06c63e2447389ae80130f9c0049057150d00261f38c75029e2b0407d8319158a2aec07685d10b0e220443e800903bf00644ff40099d9a1f0c3a387bf0e6e1ef4395835f045e0b4c67883e9071a0e3c0ef81e319b205e446480eb05421bac00486b887cf03ec18c8ac5029e03b42e88ac3003a329c1ac82e11ed5053e18b80fb06322b1455d80ed0ba226bc00c89ff03c2053c522822f150e0f0482b8ac2829f26bc00c89ff01f62aec18c8ac51f12047e1998ac281f70eec07d8ac31cf626bc75b8ac1148a03b42e8801920ae27fc54390230f261cac6ef40fb948a00647fd89ff03b634da076c0ed01f62b043e78cc5023e18bc2228b68823f047c5618abb021203ec560814f01d903ee08f8ac3003227fc07d89af07ce33fc55d43e79f9e00644ff8a4505a60f9c3d3872b1bc20bb21f3c0ed023e2b0c5e68cc51ba219d46a38ac481f703b42e18e7b0c32047c56180ed003a19f410b80fa823f03b41f38abb07d62b143378565003227fc82b8cc90b2a2a1c66282171b8e1f3c52285c315821e044d740ed803227fc0768ac3023e100c55d8fcf1a6e2912201cabf0ae2154418c8c151589047e0768ac3157e00644ff81db1ff62aec18c81e1158a26bc32c8c3d15863fec55d83bf05ea085c33e85950b2e28d431e8cc51aba35e2076cabf003227fc2c39057150e0fac562841b1576154408f8ac10baa107c0f18333148a0b4c332835f204e100c2c187bd0e9e1cac3c3876b0e0633c40ea83a901da2f4a20fc3eb158a415c543801913fe08bc63a411f88362aec1f58ac520ae00644ff8333111e36144d784e903c2047a20dc3eb158a415c543866f157e00644ff855d1cf63f3c2ca89af148a0804169835f19b2100c39a8ac10e56106c7a0411f823e252a20dc1db03c2405455d411f823e171400f8aba823f2914543811f191d100e332867106150fae20f831887cf31f46754267913a0e1413380c4868309e445542f5878200820e6c1cd003207fa125c5c1196e387a089c2490b860abc15d80fd0c96044a0fec65302be157c530824903fa0bd42718cc10536385482f83411942092a1e8c65d1e6101c61e88070859b0c3c1fe82cd08ad0f762ab8d6687a307e41e843d78abe03f21e8c217106e0b8c5df8d9e878f365422d43bb8aba0f3458a43b59baa20ca1d2cd9520d50e6e2ed8b3e865b0e140df832d1a950cf61df87a2867317040588437092a067a087c4a30ae2) (ReplayFast.packedGroup 6 0x1dc0ae8ce51b7601ec1ff81a9086a045215cc01910390ac63288caf010235d4328807f00f201f462085c7199e31e446b881310ce23646f588b10e2e006c3b68bb681030204076c501105d020640082d7010223bc0d2863f11960ac4703408185ae0aec1ac81b900fe01f41b6836b06ce0da447c88590cca308447a8f4f0b920b0c32080ed0572024c2a480810c590b5e40c82d711de0aec03c807d003220e416c871704c20a741b942d985b2236c75b88f500fe01f43b685a906da23e216cc07900fa2ed216bc81900f201f417d88db0032370c41c900510b10aee1638d430576206416b88f91c12350c14e807f00f201f419582c910b223d4169825d04c2078438b88db0eda0bec2d488ee85af006c46542c7803220e2160c863003621ea14dcb7b16ee186c5bf4297810a021c05a80b720050a361bf82430053138c014835284ff021c1e941b5858e06d20d3c1a7073d09c61e184d284df006450b424d8032067a0f6c1ed09da13c48488008847f076c1d741ed83da13b44ad41ed8d0608fc0f6823f049a15441378d47182a1e9c3d686c3004e0e0c0e7813d0b9e1182137c01b0219093611f801b021a09dc75b83830baa13a46a382c50f5a143c3618e82847f13b411f41bd83b606f211fc01b047e25744b3856f12c108fe27483cf0bba127c6f2830f084508f653b845a832b14a40ca8d0483fb33b406286ad051a18b20fdcea10149078e16c8542823f409c1698665023d070e6f283ba837b0cc41cb41bb804e0b020d8c4110361067e1058a36831b180417e4049880201220c5c4d50699046e335811a830f31e40aa416195260a944dc41559bf6051e0a38027158d051e56381551492051c5458c6d129d05560aa850f0602007456c884f129d05564a7814715160c0400e8ad902aa0d641a28e0882ab051c54581b90086280c18a8cf50f7a1cac7cd8f0f158d051e4a78147062a29241af800d0032280c0aa8ad3183a05b43de87c3054a1cac3a38325136505560a3801d09de2b620a3c147129e19441708ac718ce333c6578fe8828f2b6418a800d0cb21a1c3d887470f4a328c170894f028e0d641b38ca7183a0cec54585d115a62b543f9838c828f41ec5634145860607f2085cf0307b502e664c80b9204503d62ff80f38cea1f1205dc1b5073e0634304405d86ea179c0dd401b803627bc305851d0eaa227474f853319c234c4648401b9bd2006c648805d0a3a3dd424a80f30c8a18ec05d40f383c618440fd40e396da017e5d384071745006e3f380271bf6017c74f851d00362fbc35786b11b5619142e885070a1210b471e8187037a03cc60680f50216122c01080a3184600840718a831cba338a085c4450a8236ac1878145021503d628e8bef00be1ac435786450a12061c74f80f30042141c6068dab1c7a10b42e8854301ea0c640a381491845051e05180e31506297c007877505ed03d628e84ff0a85006e0de8dfb1d3e147407a8c430536198435284870a8607dc00d8147052d03d60c5837f03f619140e1409b9b860f02026c0191411009e04d804d004d02ae34c8641069d01362e3843d01ea14e420b85b7009a05842f9812b1b2a220a013c0270b8e026c0aa80ab15f505560ae81548157171c04d8e97015614140aac6990c820d5204dc09b087a171c0aa85050d32195405541558b8e026c21a80851c7e147c6958d50820309447ef8c048137171c34c85c70c7e28bc283809b08b6125c2538ca9178618aa04dc63f0a0e28bc04d8497094e32a45e18e74813718fc4ed80270b8e354c0cf40278b8e026c0138c291d6e34642b482bf020209d4137809704862f0c6ca862c8203009c2e386991d6e34642b48c2901360404121826b078d040615f86410ad2171c138834f012e237c6a040278136171c2828435004e1a6432082bf14760d441aa8c85012e129c11f4027813610e421a8505010e171c013801305d20d5c51d8355190a0acc121809704ea0e9475b8bd91f29026e75f823d1eba3afc283863f0976040404d824c820330a42e3845b02aa04046ca423f8b8e09c413a906b048e344a11ec15f003202aa0eac15d0baa1de40ea823b085a21d41aa4235830a0d92089c5d5022503b60768270841737ec105422f85c208967f48c66841728a41058a1309da197419087a70ee61e1c48f8225014a007e26f801e844b247c1258a1e841728a40848129143d07fe2ea8e7e8047196c16b858c8023008c0428011010e07fc2e185b8802f00ac00b81fe840f033c11f80330f6908161af8f1283c714740fd829b0d5d077e057828f1f4d07363a4842e836f01fc23184e4836300d4105419984b600ba0bacb7d0d3105ce6f1823482db19a41af85db1e25058e0ae88e882830a9464740fd86b23f1a068c4eb1e3d028e4c180a3164a0d640688aaf20f6319c3268a7911820d7c5a540a3964a03f418b824b014503f60688aaf169203f44ea82a5071a1cfc651814116962c94125816b168e17dc19d41418146221c59240fd81fa32c44608b2481fb2d2c59280d1155e092c0ae816b157236ec2fb8d5481a3034425180fc81a303f40db80d08203090c13840fd81fa260a04cc5cf0efe02643ee40fd81fa34f406840fd969203446e18a7906b20da41b68b4b0cca03f459b8141168e0cec3de878702c608ec080854d0afd058e57980d08283173412483d681fb)) (q (ReplayFast.packedGroup 6 0x3d9c08e87ad077e1b0c1ba891680df02ac00c8829042e01bc13340ab8032086450c882903b63e2c50d810920e23bbc0f380a5196613a40f6887107e230c204dc0970032288402280610032025c51086870f621d1c41d83c508d227d44118393071a03540bd828709c9025e84c8c410631022e04b808a80e3025c599867300e22b8c5684097813601c456880971b922c7a04bc09719fe272a04bc09709aa2c7a04bc0bf01b20f02038c071011722a4599407180e22cc40798aa51d6e025a038c0f10d161eb436180f3154a01c4596808b164e07cc4e580bd12e5022e05580f10d161eb436180f3154a022c58f8e7b1f9e217c4e5408b81e602fa038c0ab066203cc552840111a6022c04b82170cfa39ec03883b481172c9c078868b0f621d1c3d686c301e62a94467808b1396135404bc097163d022e030808a8157006451180f30d0629b401080ab1a6e13f458f408b854a32745fe84f501160354246834881e7370c1e08dfb163d03c627484f116be2cca05fc097154902ae0848b32812f025c251897301562bd459940ab8032025c4b98a2319fe272c7c382bf0315025e00c809716662cc4511897300c23a4c0ed8cff1396233c02287ef0d0e0a743d8883b0d820f143a3828708d20e4c06a83488137006451140978ca231e44b9408199ba363a03fc0f11bad01f623d812e805302fc1b5815719cd004e0b28013005101ee4c489850baa263203cc4af0b92025c11e4077951a3c4a030c08100c21e9c03b86870cb6049403d8eef010201843d380770d0e196c092865d0d16351c03d88ad09e20ee444d407780c21e9c040807700c21e9c04080791a8e216a03cc01b108d01de32f868680c3018403d807900fa01dc12487eb013a302a03bc2c300f5018603f809b015601e4030871900fa37ac0f581f900f601dc75b88c3087a12f44ed87fa80ff01fc38c8061010201e403e80ab177637ac00c8827004e082a055c80f00f6092c3e4409b8df201ea03fc71900c201e403e88131bd622c401388d880f701fc04080610712008403d8dd30f121ea4343868b03da04a4022407b80f623ac01388ba80f701ec479801b117501ee040806100fa351c3d380790e3237ac40b87f700f622ea03fc2610136020403f87890f52351c343868b11c2196c09280811bca13c444d407f813602040308389004201fc09280ab022a358c25b88e0815702ac6fd88d881573adc01388b080ff01fc03e8100813703cc32980ab024a026c3d387870e320204030807900fa05146f587bb17721a620a2ceb700fe01f447581018aae16aa079c0ab024a026c3d38787010201841c4802100fe01f446b855706fa36042d640ab81361e9c04080610712008407988d706fa02aa079c08100c20e2401080f31dfe0204030838900420b8472281010a0602ac45d4101810201841c48f55004103ce040806107120df401040ab8f0e358c2e890388137020434581ed09d201dc3cc40938cf20cac42140618102026c34380810cbe018442380810cb60494298809280c3020404d80611ece0492030c081012605141e0809b00ee01840f484b50cf602ac7fd855d03f20f342b140ab8102351c47040618102024c0a283c100c2026c05588a107a2054400e40ab828a026c040865300361a644fc85bf03da1a12030c061095a024a030c0930156171403f807900fa13546c68f9900c20404605844918a9018604d808101260b241d5806103dd02ae04080930782026c425865f0d0e020204dc093015637ec04d8027010222c425683c08137020404d88d881571e9c0498081028a0f040b980f3035213541298bb911ae0db412480aa83531e9c0b980f301020f043d28ca300ee06a442588d711c2197c12487f105060d6404e823085071a8460e85d118ba04920d4c4d502e503ce04083c10f0e01fc03e85a91fe6358c09285d101e61354470417381020f043d3878700fe01f40b985a91fe6358c09285d1035203cc47041a98f0e01f47f981250b9637940218f3b0e561c6414181a910090a0e03c807d04c505ce04083c102e609866fd88d682e702041e081731bf6204a0d4cf41100505ce04083c103521e9c38c807d00f2098c0ed8081078205cc12587f082e718642af8ffb02e506a66fd88b082e7006c0b941459b86024e15c8093100e020467f82828127024c3f04115810201fc03e8c071a8d024e0a2809310e6020403f807d03521e9c3d287871946098443d85a910de0ca41ac8ca7183a0452130c1451596218a0d4c2610101051615c883d028a201c0d482839bf6219a0a2c081004201dc141814510cd0a0e08480808127020475b88670212006440e8eb710ce1f840408077056216f415d887b1f12201c0d28e0b0c7a0afc2f882831bb2024c6b742bb87920ac675b8867010221bc6e987890f5209866a382c0835301e403e9004810306a404087d906660ac2040c1a900321f4404087e105761f2403c807d04c20b1c6bd8f40858f0a943fd81e11d6e1fc2130c1a905761f2400c87d105a60ac403f807900fa09740ed81e10fe21be43fb82610e2e1db42d58557068e3af409242c380ee057a15dc853056320040d4c2b1119606a438b876d056201fc03e801b11f2009c47a85a9049623ba0d4c2b103522064040887700f201f46f588f51d6e236c5dd82c683530ac403d88ca822b0b6c092407b813a) (ReplayFast.packedGroup 6 0x2caa079c2d30cda19d4051801b0cee036c32b869b00262cac1f083dc81e3153c2ab8b3c817f32b408b40919bf60242056c6af09121ab2048c0bf03723a6404880ad01820ddc0d385291a0a300c66e86b11b8a035631d8cce812302fc0dc80d506da1ac4293809081ab06e406a8e9919c2347429386a9036a031205fc36d1fd602fa06ac28f042902fe215801b01730f044b4403b80760dca048cd2d073d02367668bd508ea0d7c16987470e621b141c6838f1e823364069817d01a901c625c860f1b3e3fea011c5db0d36153c18080710046383c4b18f8b194e1eb41a0877d0d861c143c28fc908ca035c05f40838a6e068476f40019ed602341bc837b042e39bc2e08d39087a06ec75580830696063c0488000811b0df41ac8dc3038601643d887470f4e07b47f48027011a24244878c2b121502360f6808d1fc202e41108949113e044c05240e18496089205ccaad18562a9a046c20b19fe25e202cc68b00b201c40f68eef00e21a1c345805903da196c32e81f507be02bc27880090ec2257a038c0590d0e19746a3826f0d16351c02c810d0d0e197432d8b0900e22c040de8e9280e31a2c6a38059021a1a1c32d865d1bca2c2202cc0591a8e04a403840598d0e006c022403783b603c438d803701e608ec13180890cf2157c7dc865303f201646cf82e30d29016633c85bf0ca60b8458283b108b900de0ed80f10e361e5405c85bf1f72016411d825f04c60a7c153808901c2122c01b8d9f01ee116a01bcdc303b603c43df8d9b04421a1c3d3872b05da0bcc31b82d5006e0232070cdc303f207ac0ed80f10f2a18742e88fcf179a09fc04480f10f2a366c11086870f4e1cac179810501c23f24792894881c33c944a0408d9b86366c11086870f5a1df404485bf0602122c30d808d0db21b5438282090b1a41347e78ab110d237bc07082c480b3076c078871b0f2a02e46e18fb9060201646c885d10c3e0a7c15380f71b3e366c11086870f4e1cac17682f305aa03d41318037011a1b643828209189e087c62340f583b603c438d87950172364402c85d101ee187c14f80f481ef16fc72640f59b863ee42cf81db01e21efc1808d9f1b36088434387a70f5a1cac3be82ed0c6e0b5412087110e261c1439d8d170b1a03d46f78235058903d60e18ab081e7076c078879500b217448118d910c0e19e4241855f0b7e3ee432981eb03f2370c2be8d1305ca03dc3278c270206112c49e8c3f02dd03c639687a91daa0bb2030c0610de903860308c4c800f018400340a780c2029a035c06100d5036603086f081ab018478040c980c21e5a05fc06117c902f60308756817701843cf40ab80c21c8204dc0610f4101fe0308d1480e71464070406f83c227a2009c08b002601bc0398b2f21320032039c08b00fe3adc039407f8b8e022c009806f1d6e0c6484c88cd203612a46a78971187e34a404a8d05107d01be03f806f1d6e102a03fc06f001a01fc462832c80ff0f046fd8b1a80df01bc75b809b00de0864006406f81360c6403f8b1b00de042203fc1c100fe008204dc0191bf60c6404c81c100420df474d8ef91eaa17ec1d08d2b17b1026650f89c719fe2c6a03fcfbd04863a6c170837d0b923be47aa85fb14760acc24d406f86fa093c7de88b51df208ec0f685d10d161e9c3c38f8716364144594401380261354045801300fe026403783190136068c02280ab00a607441c28fbf1eb20a340b38be281571a1c3d686c31d2a05643b0848b1076187414e85d1111a00841228d26813722cc2e786990c8218ec7ed81f681330db47f5842b1a7a0f0404bc4d512d101fe0458097002601bc03f809903b6083a04cc099049202aa04cc52b163a1cbc3bb88d50bbe028a03fc08b012e2b3c009806f1656135458e807f013215444b8809d013602ae7a08fbd14d5026659584d5163a15444668971013a026c1768f4105a229ac12382431f7e416c0ad809881371cbc3bb86b50af101fe04b8acf119a076c03f89710fde0a243b0407f812e076c44a89708027022c009807f1bf6025c4e48aa3054a231c0378b1d03c2026c53582d31ec63edc578872f0e560d641ae835b01461c743c186c30e8209945fe80c9207217442ff8621165615440db85a481370df477c89c90ba2053a03fc08b002601bc03f8cff013602ec2e880ab01262a6a055c585015619e4170837d06463ef432985af052a193c6eb80ff079502ee05d837d1df102ee67f80210b3e02ac54d8a6300c2197c1528cff115e34dc3608f430d0e0f1441d81dd050e0d7408287a70f6211a438c874717fa066c06a86e50e2a09046f5808902ee25a2055cd6b0041026e54482a50632024c2e8809b0d0e1b041ac8ef90042071c2df8c4a8137197c32d8a471f9e2b22049c2a5008a0f1203fc08b00de26c404989c10b0a07e40ed8653102234dc4ce867905c20df419183311ad2048c10981cb00fe3ef2049c08b0212011434387ad0efa19e4170837d1df217446b48201042e0e444e14013811601bc04b809f1bf6022c00988b3085604cc045401381260f0453582d3139207844668f631e361cbc05187830cea03d4595836d0dbe3f547ee86ad0912064c2e8831d20a202ec11d801280df025c00c8a21105228040378dfb14320cb41e0406f8032025c5108a0113ea026c15289910432286408480ab0032086450c806f1436)))) (q (q (ReplayFast.packedGroup 6 0xf640258065080e3ebc00a8ba2809702745b6401581d20a24012801f0c7a18ec3208697002a111412885b300961bbc31289eb03ae06bc51d839d04460202026cb8b04b22e3a012c01f0ca61a5c012401f9e32007a025c0c10162030c31e86970dde020a00fc01d00ea007c06080b10186126427f830503c5007e00f863d0c76190434b88e309fe0fb4025804d074636dc0cb8d611ad20082026c2bd035a423a025c4ff07da238c00f865100960abc15e81ad17420cda025c641074636dc030404997e22de200fc01d0686007c68481ab073a0dc40a8401f856a03043bf8d4a803b007c024863d0c76027c00e864100961e74684404b803a06bc042809d003a012431e863b16da16645cd8b8d1706136c1ca80cd17021bcc5ce401d809218f4025801d056e0b2c313804d123a031200ec01d009202a41d180ad0eb602d438f40ad8c7a18ec05640b5874602a431e863b01d21bbc14582ce803b012400e804b1e32247415782bd08a60e1a00ecb9b009218f431d86410446089c50a8599003a0fd415e8edf1bb2317a056c0c303bd027e1fa8598810b06247a9404980920d0c5cd406199520d3a024c049099e1a5c5cd806104462e340e2833109ee24745d6882b098e2e740ba812102622e02024c049010a0fba043c0870bca174c5a1408787362cea042c63d0d2e021404380b5016e1c242dc8b8f175218445d885a311790126024809d845a2e6a041cd210b6501865c582271735012616480490c4a357a026c63d208a00840264049809601241658083009a18a403b84fb00c2137203bc0770011020e314863d00423acc292812a80ef3ebc5b68bab1a6a103c5d14061824e18ec320863f14763ab2024c013009a0b2c41886290d2e353c31d863f05fe07f4270808309f634d40248008809b0afc32986510caa410c40d8b8a8097007c3209018803f088c5cd401d8d2e09cc054400d86be0b4c177872b0e820e3c1af87350e821ef466c811b071a2f54766828501a614440304009801235d400480770032007c006804d009600344f0801d001a27c42b880f90dfe0a942e7898e809b1704052400d809615c418c800d001219440c38958801b0074026800d003e28f2006c01d009a171c00685c1151e17542a885cf134a0b4c3328f630e5e1ca43c18ca30c72169481084b1085a143c2838a88809b002402680779c6e0032026c5cf009a17044da8551003e047c4cc404d801219440f08141003e061c493401f8666002200ec5cf003e0024021801d1cf2029200ec01d0012415c00f85cb028e39e452689b51d522b72025c5cb028d007e00f8dfd0019007e30c859f00120d1482b8ed10cda0b74085401d865e0026004801d003201340a382f500b21e9c3b98787009603e405286590ade007c48a404b801200740268147009602b474980e503b6051c17a80590f5a1b0c3d3809f028e0bd402c87b10e8e1eb436187a70e561dcc04e80770b9e30cc006805d151d02b617a8cff00b21eb436187a71202254c04fc5cf039e0c5c006404b863225640a382f500b21e9c3b9831915d23b6c1df855100323a4c11f82de803b00246fd804b003a370c6fd81470632012c0048019013e170414b894d02be3294480409f9bf6012c004801d05c201643d88747028e00641258a01151233fc74983811361012e6fd8147001204246fd80090096027c48082031299027e6fd8077828e1684087404b80b21e9c00c85bd028e227c48a8a01094610f4096804a809b15c40aa4009809a255c0798a93015a003404f8aef0012051c03b8acf02ba058c6ff8dbb15ce04140cd81d50f121e34396874719e20e3c5468a5080ef00240a3895701ca092c567400992ae027c57780f3152602b400684d502c22b3c0b5824b00122b9c33186ff0baa01dc52840f58f121efc19a40f392ae00a444b80d582222182056c027159d0256065825b055501e61738bf28027004c04a80791d2a0fbc03c801301ea069426a9091173604240a18277175902561988a5a8027006c04880d5002601140868687015a02540798109138103ce048801b008a1a1c67f81c7153502b600d801901e5025617d80f48027035403c82e11fb63a6c1be80ad187e1ab42e88f590a1e22d402c87a50ece1eb4361801b0d36043430e848b0a9613a404a8013137a12cc67d81019ed6270a04ac101012a006c06a8cff1bf6040a086c095003600646fd8098820701640488019153602640e389c08203016404a801b01221a0c06a8019033e03ce1d689f4812b035404a8db101ea368c07940959d4617f41c280d51b6201e467780c50bfa0e1400d831b012903de00c80979206245c67f896880f3025c00d896900f203dc02c87a70032006c07fc917113e240a07bc0530036025c4b440f38b8217bc2518e75032a0b2c0fe40979d6e006c4b780790036024406a80450d0e24f40e3890280f3025c127807881e33f9c012407980f2025c00d80d506fa0b8429786ad1ed6390a03ccea3012e17f406a8db1064e0e1400d80790189025e029801b012d036e084896881ab035433686770cea19e400d80f501b603cc07b80a301e2195c07f8319163a0f0c68f82d314d503fe00d869b0802004a07bc0f50036006451040f581220082079ceb7003619b4597801b0cda0064510801b0cda19e4535801b0cda19dc57c866d0cea028c00d80f30ba6) (q (ReplayFast.packedGroup 6 0xc6574015802203b44b84011800635fc06d400b8032245a002c30100a624fc002830100a6004c4be4007803228b2002c30100a6197c00280190d0e1e943d88ca3011a2462002c35f06de197c7a88c8d0a1e066c7ba830100a625e2001c005098e2e6c001814b175900165cd80050d2e05d2002c13f0007000c2518003002a3ec2001c00b000e04d40a4813b06860cc40088b6d000600142a18017002a2e4c5ba829b16e62f4402440178016001c0a484c71759001e00280071aee0022008c015000608cc0018b8d002a00145b68b93000e004413c8017055a1c94366806c802f00440058b6d000e194c32a8651033e076c00b8d3719fe0cc453840178ca219540cf86531682005c00e8df3003e1b24037874b0aaa3dea00ec031006a3d5a00bc6530ca22d0432a819f0a9e01bc1988a82801700540018236800f2db40028bab0c8e005c001c0051756000c0158007001600741988c9a803b00545ca8b8b04aa2e3a005c007005600545b680030016326c1888313002a00145c98055172a2e2c5ce8b81006609ec0c080d917621b1c03b8ba90802118c035400b805600540028b6d1726000c5ca8b8b171e002c2008faf00ee38c45d88d231751002e00a802b16da2e2c0028b931b721b243868015172a2e2c0058b8e800f00ac00a823880072db400a8005000600442c386971756001c5d88591174e3ebc0128b9b043e0072003c63d0c7617440038592800700440028b6d000616445d58bb1000f001c5c5802b843e2e6a003c61b04fa001c200840f17463c843768b70800f00cc6f986d30ebe124a001c015000a2db45c982110022161c329865517562e9c7c68faf004a11942e883bf1d1a000c5c580331be61b2436587070d760f945d4844b000e2e3c12b82071c5e0792012cfaf084a002200ec2751716112c0198df3175235b46ab4011802a2e52003c5b103a5001624f8005000e2db45c58bad003a012a003c00700222db42a08005002a2e545c58b8304722ec409c827d08ea026c5c04007800e2db40028015062211f40048015172a2e2c119802500be11440cc8b70804b16440bf802b07f1004629d8bae800f2db400880070a8200545ca8b9d00662e0c0bd838b033900460028b8a800f00145c58b6d004a2e9c0198011004a00e45d684010b0e005431e863b007e2e545ce85991f1a033c13d8007053201a401780e70d922ebc3838c0907ca2ea201fc025084e00e2017c185005d00e60128005001200fc5d68009002a012c5ae8b6116ca09ec02d840516c611142288b6716aa11ac01c80cb04b6023c0bd818516ae14fc5b5404b80120054208840d173e2e44228819916dd00fe5ac8b87081a2e22012cb6d175a127c00ec69700123dfc012804f098e05d2008c005002a00445b68b9517162e745d780cf04f600cc0c2849f001200745d6802f1efe32e45d3401d893e00545ca8b6d000a2e2c13d86970a822e0c00e82cd1c62136c5d48b8108da026a00ecb8316da00145c58033174e001c00e402f881a11c40354017802a08ca008c6530d2e03c429f8015172a2db40028b8b019e2e740088ba3002e2e0c00e803f0da21c9c0178232807f01a40d884011c762eb2017c015172a2e741c5827b0c821b5c04a8b8f16e20a4406f807d06a100760bd8015172a09ec0678ba700be01a403586d108e611ac3938bb117521b5c3638b8e802f01845b1803f16b1004665c800517162e745d3853f000f2db40198015172a09ec5c1817b000e11ac2228ba8800f2db400a8b95019e001a002c0150ca618f431d86510d2e19545cd801d00a20094222821f0b320014051907f08fa005c00881910b722adc1298245174e2ea45b68b95171a016c23580cf04f200bc3578b9d0e022e0c0bd838b00fd00be5cd801d043e18ec31e8051004a16640028651014641fc32a8653002e00442228697032216e45b6826b16e22e3400a8b9504f22e9c5d4846b1ab619845d78b8302fa031a00bc01d00a200945cd821f0ca218ec31e8599000a028c83f847d0c820e647ed8610800b2e6c00e821f0c7618f402880250b32111400a86530caa004c0178399174e2ea45b68b95171a2ec45cb846b074e033c2c4800508023e54228801716e2094c0e6878a805f18f434b83bc803b127c00480e3173600245d18b6d1efe2eb400a8b95019e015423c80090ca618f431d86970caa087c5c68279005e2ec42ca8e31084236cc71d85b31752136c00b86ab175e11bc5c08253030602ac1e1801c805f00d409c8b81002a2e545c68279019e015434b8331160e05241a18bf100ce05d45c18b9d0d9203ac0bc8bd10dd202f45d7878f08da133c6628ba8804b194c20e86e2803f09e41068df2803b021c10d8b34802b02745b68015003e007434b8cc504da3c8422b802f004a11e415e864104d2417a017c015003e007434b8cc504da3c8422b8d890112194c32a8017009900560328015003e002402f8faf08a200bc5b84015803e002400e86530c7a18ec32a8253002a005c1148f95043a3f141fd80e2802b094c00a804b013a2db4026c01f003a01341fe847f001201847bf8bad0a7615045d78b83094605f438780b480c300d40198b84809b027400f800916e21144071404b802a2dc400f8009013a3ebc00f801d0d2e33147908456802b013412980150112007c00e869704da2e9a00ac01f0012) (ReplayFast.packedGroup 6 0x400d8b2a8003005c6fd80010006003c00282f902a10016000800300423a540d983b70059000e00081b30002000c0828010800701643d3872b000e000417782d101c2002a000c01f000a00040038003184a24b2000c005000e000c009801900b20cc43d387ad120a25f439586c305de002c1688129004e000460b897912ea0fdc49f40058006041400280231b8624fa011c003000e007c009801912fa33dc48281050046002400287a50ece041c170815309ee2574012802b02321a340e48001001500ae001895d09660b84198830119ee1e943b38659029a08ac0cd89750392353464680d109ae0a8c13d83610a220322012c00312ba0cc467b87ad0efa19640328041026e08ac4ba81c907e61b7401889768047001427f8152800b000c496800f000a01d427f86f6803f13c400480230006148c002801f125a01d42748019066228c405f804703d9007e2768003003e2572011c4f10012148c00284f1001213b4001895d190e24b2003c0190006001c6fd8918800f37ec01280130006001c00e8019041602942ea902d194e0a741ac8d43005e0082001c0170006004c011857101ed008e011805300b21e9c3c3877305c236f4015842d0a9a009c45185750066243c4848d3b121500ce02980590f4e1a0c44f824d007a04f400c8922804700d4011801900a60b8400580010065008e01a801900a601643d3889f05c215c410580970002248c011891a806b014c02c87a705e2009c07f403380a6243c4838023121500b6005815d025a01e4016401f803e04a4005401f837e06cc029801e80532c744bd816b0052006c5a2402995fe00a4555866300660d641af8c6714e500ce0ae88dd0066143c5e38df70c9a0d441498035087e30fc06e4035979210b45e3823b02ba006459e872318422d02019c8dd02ba00a4555801914561a8c3de87c30e561e1c3a3838f033605c40828cf105de29cc31b82d118ce0d5411d80331ade10fc28d8825167900ce0ae8ce4805b18d40164031867a002a014c02911ba0352017cc670015000e0018c788057000c51c40258006367200ac0030d31003e0078014803f00144964015803a0082008cf0f0015003e00a83c1001e01cc13b400f8022003c1e0809112fa1ee41ac834300c5003e007801f0cbe00541e080170022024428780251a8a1a244be87ad0f4a1b0c3998979037e01cc2a4895d0916144c2888fc903fe20ec30e827d0ba21a740f88fff139e071415380ba804b009c00a401f8782004449640158172004674c83431c12185c01d8c1f092a075a007c003008637f41e08a29012228b400781b913560282007c04307822462005c8a90006367400a84d5003e00540078011003a008402c87a70f0e1dcc0058019014a00944228a18803f003c009800b002a003c008801d004201643d387870ee6022c32c801f1652137c58d401f801e022c32c80110016005400e802100b21ec43a387ad0d861e9c39587730f52007c0158b191d26076c02e402b80220074007802100b2002c00a808b0cb21e9465187ad0d8640b4805833b053a122c1ac8056803f2a6c54f85d505c203d200ac01d003e00bc00a802b006200cc04540318026003a015c00f0022008402c87b10e8e1eb43618cff15362c647f081f3054a024c1ac802b162d00560078031002a007400f800f006e00d48164037801e004401080590f621d1c3d38719153e27147f080fd193100d600786590022007401080590f4e1cac017801f0f4a328c3c38033054a2a7c176833b05c218dc1ac8169069d00ce00786590022008402c87a519461e9c3c389c506760b841ac8e13020100c6007801f003a004401080590f4a328c3d686c30f4e1e1c0ed8013011619640188ffb0b0a002401989a91016271435b89c305420aa419d8fd318ee1f1c1b080a680670a9412a8a9f20022a72018c00f03b6004c0458963205a3fec590402f803e003c008801d004201643d887470f5a1b0c00c89f5014a26447f081f3054a408c1ac8a1b005740b42e89039011500960fd8a18803f007c00c8a1e803f0044007801d05d60264594802100b21e9465187ad0efa1e9c3c38301003e076c2c280131ff600240458b2307e6136480085e50b763e4c2368d17194e06143858514803f0044007801d1652008402c87a519461e9c3c3872b05da18dc168801f1646384c248808a803f000c0078011003a008402c87a70e560bb416882eb013223142ae807103850056009808a8023004400e8dfb0032003c048808b002a351c16882e10f4e0f043958a6314322c5c58c87e501dd00466fd800f002200760018cce8023000c29883c10122022c00581b9163226ac00840159bf6003c048808b001606e46a387a70f4a07643c38ca307822c5c7098b188023367458d400f8006002c63c8dfb1639002e00588a912e1002e00e80130116004400a800f12d2002c7c489030fda3a4c0ed831712de008c4b5818d003d0076009808b0022003c4b480590f4e002c7c489030b9e1eb43618773008a25b461e8edd039e0efc004833f12dd003e008801d00b21e9465187ad0d861df4009808b008a3adc3f4896f004a25b48058fd3205a0cec06b818508ce0a841ac8dc90662029c0048c59001e25aa012c02509aa240a012ceb712de002c01b86f8803f0c24107824901663d1415e401d927a00566e18014802f))) (q (q (ReplayFast.packedGroup 3 0x1c01b800d0056002c0ae816b01ca009c0008035054a05b41028f15007a17442878de51bee142c32287ae80530034117800a801b00a4019800700160064052803700060084017816b005a106400640298062002c0ae82e118ce0d541bc8247050210d46dd8ce51955000600080288083000403d403f8002243201ec001014500ee0008970807300044c4403780022aca01ac001169900ce0008a7e80630004478402f800223b2016c001161900ae00089d8804b00044a3402380022632010c00116a1007e0008920802700044b24011800224d2003c751000d003e0008984800f00044c28005800203946fd80288007) (ReplayFast.packedGroup 2 0x4001803f0076009c01c8dc3004a0a940f0801b000e228c2e0843d0672004c0068009093e336c07d845b077e02bc04490031f6608ec31b825c801b102413885d11b8e00f2001c00b1bf6000401f81e1003a000c6fd800100163a9c008400b8032007a003c03b0036008a001c00f0006008401480330cca)) (q (ReplayFast.packedGroup 1 0x32ec00040058a020002001c3470003000400a80170b820012000c017001637ec000803f0076006c01380390006370c01280070082053a003c00b1bf6) (ReplayFast.packedGroup 0 0x3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24744 : (runProg 6 (evenMask 217) (s24744,get4 s24744 0) p24744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h76 h84 h93 h94 h102 h106 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4115 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5355 u45 45),Z917,Z917⟩,⟨Z1818,Z6926,Z1818,Z1818⟩,Z2863⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4479,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5505,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R (R Z7821 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3069⟩,⟨⟨(R u65 Z430 65),(R Z4925 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5806,Z1341,Z1341⟩,(R u112 (R u76 Z2287 76) 112),Z3498⟩,⟨⟨(R u7 Z722 7),(R Z5048 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1595 93),(R (R Z6226 u52 52) u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2610 u116 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4278,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R Z5395 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1849,(R (R Z7200 u52 52) u116 116),Z1849,Z1849⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4599,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,(R Z5629 u45 45),Z1191,Z1191⟩,(R u102 Z2068 102),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z518 u12 12),(R Z4950 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1392,(R Z5828 u45 45),Z1392,Z1392⟩,(R u112 Z2432 112),Z3545⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u48 48),Z5218,(R (R (R Z781 u12 12) u14 14) u48 48),(R (R (R Z781 u12 12) u14 14) u48 48)⟩,⟨(R Z1657 u128 128),Z6614,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2732,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4324,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u29 29),Z5437,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1914,(R (R Z7510 u52 52) u116 116),Z1914,Z1914⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z331 71),(R Z4638 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5677,Z1222,Z1222⟩,(R u46 (R u42 Z2141 42) 46),Z3333⟩,⟨⟨(R u76 Z587 76),(R Z4986 u14 14),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1436 76),Z5860,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u112 Z2498 112),Z3615⟩,⟨⟨(R u112 Z804 112),(R Z5286 u45 45),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u42 Z1720 42),Z6773,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u126 (R u102 Z2806 102) 126),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4438 u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5480,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1977,Z1977⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z366 71),Z4691,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5700,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2238,Z3385⟩,⟨⟨(R u93 Z641 93),(R Z5025 u14 14),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,Z5994,Z1563,Z1563⟩,(R u121 Z2541 121),Z3708⟩,⟨⟨Z882,Z5315,Z882,Z882⟩,⟨Z1773,(R Z6841 u28 28),Z1773,Z1773⟩,Z2833,(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),Z5361,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1823,(R (R Z6957 u52 52) u116 116),Z1823,Z1823⟩,Z2868⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5590 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R (R Z7830 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z467 76),(R Z4933 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1361,Z5810,Z1361,Z1361⟩,(R (R Z2344 u110 110) u125 125),Z3505⟩,⟨⟨(R u71 Z736 71),(R Z5054 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z6386,Z1606,Z1606⟩,Z2632,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z5405,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1869 u116 116),(R (R Z7288 u52 52) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u71 Z318 71),Z4612,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,Z5640,Z1202,Z1202⟩,(R u112 Z2073 112),Z3257⟩,⟨⟨(R u76 Z529 76),(R Z4957 u14 14),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1423 76),(R Z5832 u45 45),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u112 Z2437 112),Z3563⟩,⟨⟨(R u112 Z788 112),(R Z5239 u45 45),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1677 1),(R (R Z6666 u52 52) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2743 u54 54) u61 61),Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1058 93),Z5448,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1954 102),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z336 7),(R Z4642 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),(R Z5682 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u42 Z2151 42),Z3351⟩,⟨⟨(R u76 Z591 76),(R Z4990 u14 14),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1485 93),Z5866,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3620⟩,⟨⟨(R u1 Z823 1),(R Z5290 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),(R (R Z6804 u52 52) u116 116),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u126 Z2813 126),(R Z4055 u14 14)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4449,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,(R Z5485 u45 45),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z370 71),Z4707,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5704,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2242,Z3422⟩,⟨⟨Z680,(R (R Z5030 u14 14) u45 45),Z680,Z680⟩,⟨(R u93 Z1581 93),Z6014,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u121 Z2548 121),Z3754⟩,⟨⟨(R u84 Z892 84),Z5322,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1793,(R (R Z6854 u52 52) u116 116),Z1793,Z1793⟩,Z2839,(R (R Z4089 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4224 u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),Z5386,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1833,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1833,Z1833⟩,Z2874⟩,⟨⟨(R u102 Z286 102),Z4502,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1167 71),Z5595,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2052 u38 38) u48 48),Z7845,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z478 76),(R Z4937 u14 14),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1372,Z5814,Z1372,Z1372⟩,Z2418,Z3521⟩,⟨⟨(R u71 Z745 71),(R Z5200 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6506,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2658,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4297,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5412,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1897 u45 45),(R (R Z7421 u52 52) u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z4627 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,Z5646,Z1210,Z1210⟩,Z2083,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z575 76),(R Z4962 u14 14),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5836 u45 45),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2441,Z3570⟩,⟨⟨(R u76 Z796 76),(R Z5250 u45 45),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1695 65),(R (R Z6710 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2761,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4353,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z5452,Z1072,Z1072⟩,⟨(R u102 Z1963 102),(R (R Z7665 u52 52) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4646 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5686 u45 45),Z1235,Z1235⟩,Z2196,Z3357⟩,⟨⟨(R u76 Z597 76),(R Z4997 u14 14),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5871,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z2512 57),Z3651⟩,⟨⟨(R u65 Z847 65),Z5302,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),(R (R Z6816 u52 52) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2825,(R Z4059 u14 14)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4458,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1126 u94 94),Z5496,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z402 1),Z4716,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5790 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u42 Z2256 42),Z3428⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5034 u14 14) u45 45),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1585,(R (R Z6094 u52 52) u116 116),Z1585,Z1585⟩,Z2560,Z3775⟩,⟨⟨(R u84 Z902 84),Z5340,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1799,Z6864,Z1799,Z1799⟩,Z2854,(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4247,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5391 u45 45),Z961,Z961⟩,⟨(R Z1843 u52 52),(R (R Z7156 u52 52) u116 116),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2878⟩,⟨⟨(R u102 Z291 102),Z4510,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),Z5624,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u112 Z2061 112),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z493,(R Z4946 u14 14),Z493,Z493⟩,⟨Z1388,(R Z5824 u45 45),Z1388,Z1388⟩,(R u112 Z2428 112),Z3528⟩,⟨⟨(R u71 Z751 71),Z5210,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z6554 u28 28),Z1649,Z1649⟩,(R Z2663 u116 116),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4307,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5416,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1902 102),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z327 71),(R Z4632 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5672 u45 45),Z1217,Z1217⟩,(R u121 Z2125 121),Z3319⟩,⟨⟨(R u76 Z582 76),(R Z4979 u14 14),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1432 76),Z5856,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2453,Z3579⟩,⟨⟨(R u112 Z800 112),Z5256,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1703 65),Z6728,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2770 u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4363,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5476,Z1082,Z1082⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z7716 u52 52) u116 116),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z361 71),Z4683,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z5696,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2220,Z3375⟩,⟨⟨Z629,(R Z5001 u14 14),Z629,Z629⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,(R u57 Z2524 57),Z3663⟩,⟨⟨Z859,Z5308,Z859,Z859⟩,⟨Z1765,Z6831,Z1765,Z1765⟩,Z2829,(R Z4063 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4466,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5501,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R (R Z7810 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z422 65),Z4731,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u94 94),(R Z5794 u45 45),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2276,Z3471⟩,⟨⟨(R u7 Z710 7),(R Z5044 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1590 93),Z6134,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2585 u54 54) u58 58),Z3782⟩,⟨⟨(R u84 Z906 84),Z5348,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1814,(R (R Z6879 u52 52) u116 116),Z1814,Z1814⟩,Z2858,(R Z4108 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4191,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z5357,Z928,Z928⟩,⟨Z1819,Z6935,Z1819,Z1819⟩,Z2864⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4482 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5506,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z7825 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R (R Z4929 u14 14) u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,Z5807,Z1352,Z1352⟩,Z2334,Z3500⟩,⟨⟨(R u7 Z723 7),(R Z5049 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R (R Z6342 u52 52) u116 116),Z1597,Z1597⟩,Z2611,Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4281 u45 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1001 84),(R Z5396 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1865 u116 116),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4603,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,(R Z5630 u45 45),Z1196,Z1196⟩,(R u112 (R u102 Z2070 102) 112),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z522 76),(R Z4951 u14 14),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,(R Z5829 u45 45),Z1393,Z1393⟩,(R u112 Z2433 112),Z3546⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),Z5221,(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z6622 u52 52) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2735,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1051 93),Z5439,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1923,(R (R Z7520 u52 52) u116 116),Z1923,Z1923⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z332 71),(R Z4639 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5678,Z1223,Z1223⟩,(R u46 (R u42 Z2143 42) 46),Z3335⟩,⟨⟨(R u76 Z588 76),(R Z4987 u14 14),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5861,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3616⟩,⟨⟨Z811,(R Z5287 u45 45),Z811,Z811⟩,⟨(R u42 Z1726 42),Z6787,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u126 Z2807 126),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4439 u45 45),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5482 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z7749 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z367 71),Z4695,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),Z5701,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2239,Z3386⟩,⟨⟨(R u93 Z644 93),(R Z5026 u14 14),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1572,Z5998,Z1572,Z1572⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨Z884,Z5318,Z884,Z884⟩,⟨Z1787,(R Z6843 u28 28),Z1787,Z1787⟩,Z2834,(R Z4072 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4221 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z5362,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R (R Z6980 u52 52) u116 116),Z1825,Z1825⟩,Z2869⟩,⟨⟨(R Z268 u14 14),Z4494,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1161 71),Z5592,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R (R Z7832 u52 52) u116 116),Z2030,Z2030⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z469 76),(R Z4934 u14 14),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1363 u28 28),Z5811,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2345 u110 110) u125 125),Z3506⟩,⟨⟨(R u71 Z739 71),(R Z5055 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R (R Z6394 u52 52) u116 116),Z1614,Z1614⟩,(R Z2634 u52 52),Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),Z5406,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1870 u116 116),(R (R Z7290 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z319 71),Z4614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5641,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u112 Z2074 112),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z535,(R (R Z4958 u14 14) u45 45),Z535,Z535⟩,⟨(R u84 Z1425 84),(R Z5833 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2438,Z3564⟩,⟨⟨(R u76 Z790 76),Z5243,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),(R (R Z6682 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2744 u54 54) u61 61),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4347,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),Z5449,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1957 102),(R (R Z7616 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),(R Z4643 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),(R Z5683 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u46 (R u42 Z2154 42) 46),Z3352⟩,⟨⟨(R u76 Z592 76),(R Z4993 u14 14),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1487 93),Z5868,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3642⟩,⟨⟨(R u65 Z840 65),(R Z5291 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z6807,Z1741,Z1741⟩,(R u126 (R u102 Z2815 102) 126),(R Z4056 u14 14)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4450,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5486 u45 45),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),Z4711,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5705,Z1288,Z1288⟩,(R u42 Z2244 42),Z3424⟩,⟨⟨Z683,(R (R Z5031 u14 14) u45 45),Z683,Z683⟩,⟨(R u93 Z1582 93),Z6018,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2550 121),Z3756⟩,⟨⟨(R u84 Z894 84),Z5323,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1794,Z6857,Z1794,Z1794⟩,Z2840,(R (R Z4091 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),Z5387,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1836,(R (R Z7034 u52 52) u116 116),Z1836,Z1836⟩,Z2875⟩,⟨⟨Z287,Z4504,Z287,Z287⟩,⟨(R u71 Z1169 71),Z5596,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u38 38),(R (R Z7846 u52 52) u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u76 Z480 76),(R Z4939 u14 14),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1375,Z5815,Z1375,Z1375⟩,Z2420,Z3522⟩,⟨⟨(R u71 Z746 71),Z5202,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6514,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2660 u116 116),Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4298,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5413,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1898 102),(R (R Z7442 u52 52) u116 116),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z324 71),(R Z4628 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,Z5648,Z1212,Z1212⟩,(R u57 (R u42 Z2086 42) 57),(R Z3263 u125 125)⟩,⟨⟨(R u76 Z576 76),(R Z4963 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1429 84),(R Z5837 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2443,Z3572⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z5252,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2766 u125 125),Z3866⟩⟩,⟨⟨⟨Z88,Z4354,Z88,Z88⟩,⟨Z1076,Z5453,Z1076,Z1076⟩,⟨(R u102 Z1966 102),(R (R Z7671 u52 52) u116 116),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4648 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5693,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2207,Z3359⟩,⟨⟨(R u76 Z598 76),(R Z4998 u14 14),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5872,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2515 57),Z3656⟩,⟨⟨(R u65 Z849 65),Z5304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z6818,Z1754,Z1754⟩,Z2826,(R Z4060 u14 14)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4459,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1127 u94 94),Z5497,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z415 65),Z4719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5791 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u112 Z2273 112),Z3443⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5035 u14 14) u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1586,Z6102,Z1586,Z1586⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3776⟩,⟨⟨(R u84 Z903 84),Z5343,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,(R (R Z6867 u52 52) u116 116),Z1805,Z1805⟩,Z2855,(R Z4102 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5392 u45 45),Z969,Z969⟩,⟨(R Z1844 u52 52),(R (R Z7165 u52 52) u116 116),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2888⟩,⟨⟨(R u102 Z292 102),Z4511,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1175 71),(R Z5626 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2062,Z3211⟩,⟨⟨Z512,(R Z4947 u14 14),Z512,Z512⟩,⟨Z1389,(R Z5825 u45 45),Z1389,Z1389⟩,(R u112 Z2429 112),Z3530⟩,⟨⟨Z758,Z5213,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2664 u116 116),Z3832⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5417,Z1023,Z1023⟩,⟨(R u102 Z1903 102),(R (R Z7466 u52 52) u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z328 71),(R Z4635 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z5674,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2126 121),Z3321⟩,⟨⟨(R u76 Z584 76),(R Z4982 u14 14),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1433,Z5857,Z1433,Z1433⟩,(R u112 Z2485 112),Z3610⟩,⟨⟨(R u76 Z801 76),Z5257,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),(R (R Z6729 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2771 u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4367,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5477,Z1088,Z1088⟩,⟨(R (R u102 Z1974 102) u110 110),Z7729,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),Z4687,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5697,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2224,Z3378⟩,⟨⟨(R u93 Z631 93),(R (R Z5021 u14 14) u45 45),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1558,Z5978,Z1558,Z1558⟩,(R u57 Z2525 57),Z3689⟩,⟨⟨Z864,Z5309,Z864,Z864⟩,⟨Z1767,Z6833,Z1767,Z1767⟩,Z2830,(R Z4064 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4467,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5502,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R (R Z7813 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z424 65),(R Z4921 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z5795 u45 45),Z1338,Z1338⟩,(R u76 Z2277 76),Z3472⟩,⟨⟨(R u7 Z713 7),(R Z5045 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1591 93),Z6150,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3783⟩,⟨⟨Z907,Z5350,Z907,Z907⟩,⟨Z1815,(R (R Z6883 u52 52) u116 116),Z1815,Z1815⟩,Z2859,(R Z4111 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4195,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,Z5359,Z932,Z932⟩,⟨Z1820,Z6943,Z1820,Z1820⟩,Z2865⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4483 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5507,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z7828 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z440,(R Z4931 u14 14),Z440,Z440⟩,⟨Z1355,Z5808,Z1355,Z1355⟩,Z2336,Z3501⟩,⟨⟨(R u7 Z725 7),(R Z5052 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,Z6370,Z1598,Z1598⟩,(R Z2612 u116 116),Z3801⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4282 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1002 84),Z5403,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1867 u116 116),(R (R Z7276 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2914⟩,⟨⟨(R u7 Z314 7),Z4604,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R Z5631 u45 45),Z1197,Z1197⟩,(R u112 (R u102 Z2071 102) 112),Z3255⟩,⟨⟨(R u76 Z523 76),(R Z4953 u14 14),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1421,(R Z5830 u45 45),Z1421,Z1421⟩,(R u112 Z2434 112),Z3547⟩,⟨⟨(R u76 Z785 76),Z5235,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),Z6638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2740 u54 54) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4338 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,Z5445,Z1053,Z1053⟩,⟨(R u102 Z1951 102),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z333 71),(R Z4640 u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,Z5679,Z1224,Z1224⟩,(R u46 (R u42 Z2147 42) 46),Z3339⟩,⟨⟨(R u76 Z589 76),(R Z4988 u14 14),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u84 Z1438 84),Z5862,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u112 (R Z2502 u110 110) 112),Z3617⟩,⟨⟨(R u1 Z814 1),(R Z5288 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1727 42),Z6790,(R u42 Z1727 42),(R u42 Z1727 42)⟩,(R u126 Z2809 126),Z3955⟩⟩,⟨⟨⟨Z141,(R Z4440 u45 45),Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5483 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z7750 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z368 71),Z4699,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z5702,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2240,Z3388⟩,⟨⟨Z647,(R Z5027 u14 14),Z647,Z647⟩,⟨(R Z1574 u29 29),Z6002,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u121 Z2544 121),Z3713⟩,⟨⟨(R Z887 u20 20),(R Z5319 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R Z6844 u28 28),Z1788,Z1788⟩,Z2836,(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4222 u45 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5382 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,(R (R Z6990 u52 52) u116 116),Z1827,Z1827⟩,Z2872⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4495,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1163 71),Z5593,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z7839,Z2036,Z2036⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z472,(R Z4935 u14 14),Z472,Z472⟩,⟨(R Z1364 u28 28),Z5812,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2346 u110 110) u125 125),Z3517⟩,⟨⟨(R u71 Z740 71),(R Z5056 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6442 u52 52) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2635 u52 52),Z3809⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4292,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),Z5407,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R (R Z7292 u52 52) u116 116),Z1871,Z1871⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z320 71),Z4619,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),Z5642,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2075,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z545,(R Z4960 u14 14),Z545,Z545⟩,⟨(R u76 Z1426 76),(R Z5834 u45 45),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2439,Z3566⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z5246,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u65 Z1692 65),(R (R Z6694 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2745 u61 61),Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4348,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1062,Z5450,Z1062,Z1062⟩,⟨(R u102 Z1960 102),(R (R Z7641 u52 52) u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z339 7),(R Z4644 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R Z5684 u45 45),Z1228,Z1228⟩,(R (R u42 Z2160 42) u58 58),Z3353⟩,⟨⟨(R u76 Z593 76),(R (R Z4994 u14 14) u45 45),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),Z5869,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2507,Z3645⟩,⟨⟨(R u65 Z843 65),Z5298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z6810,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 Z2816 126),(R Z4057 u14 14)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4451,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R Z5487 u45 45),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z7759 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z396 1),Z4713,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5706,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u42 Z2245 42),Z3425⟩,⟨⟨Z689,(R (R Z5032 u14 14) u45 45),Z689,Z689⟩,⟨(R u93 Z1583 93),(R (R Z6022 u52 52) u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u121 Z2551 121),Z3757⟩,⟨⟨Z899,Z5325,Z899,Z899⟩,⟨Z1796,Z6860,Z1796,Z1796⟩,Z2852,(R (R Z4092 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),Z5388,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1839 u52 52),(R (R Z7080 u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2876⟩,⟨⟨(R u102 Z288 102),Z4506,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1171 71),(R Z5617 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R (R Z7848 u52 52) u116 116),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z483,(R Z4940 u14 14),Z483,Z483⟩,⟨Z1379,Z5816,Z1379,Z1379⟩,(R (R Z2423 u45 45) u48 48),Z3524⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R (R Z6526 u52 52) u116 116),Z1637,Z1637⟩,(R Z2661 u116 116),Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4299,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5414,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1899 102),(R Z7448 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z325 71),(R Z4630 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1213 84),Z5649,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2121 121),Z3317⟩,⟨⟨(R u76 Z578 76),(R Z4964 u14 14),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1430 76),Z5853,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2444,Z3574⟩,⟨⟨Z798,Z5254,Z798,Z798⟩,⟨(R u65 Z1700 65),Z6718,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2767 u125 125),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4355,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5473 u45 45),Z1077,Z1077⟩,⟨(R u102 Z1969 102),(R (R Z7676 u52 52) u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z343 7),Z4675,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z5694,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2210,Z3372⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4999 u14 14),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5954,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u57 Z2516 57),Z3658⟩,⟨⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1757 102),Z6823,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2827,(R Z4061 u14 14)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4462,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1128 u94 94),Z5498,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z7801 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z418 65),Z4723,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z5792 u45 45),Z1322,Z1322⟩,(R u112 Z2274 112),Z3469⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5042 u14 14),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1588,Z6118,Z1588,Z1588⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3778⟩,⟨⟨(R u84 Z904 84),(R Z5344 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R (R Z6872 u52 52) u116 116),Z1808,Z1808⟩,Z2856,(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4263,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R Z5393 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1845,(R (R Z7168 u52 52) u116 116),Z1845,Z1845⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u102 Z293 102),(R Z4590 u45 45),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1182,(R Z5627 u45 45),Z1182,Z1182⟩,(R u112 Z2064 112),Z3231⟩,⟨⟨(R Z514 u12 12),(R Z4948 u14 14),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R Z5826 u45 45),Z1390,Z1390⟩,(R u112 Z2430 112),Z3531⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5214 u45 45),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6594 u52 52) u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2665,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),Z5431,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1905 102),(R (R Z7472 u52 52) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z329 71),(R Z4636 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5675,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2128 121),Z3325⟩,⟨⟨(R u76 Z585 76),(R (R Z4983 u14 14) u45 45),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5858,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u112 Z2487 112),Z3613⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R Z5277 u45 45),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1706,(R (R Z6746 u52 52) u116 116),Z1706,Z1706⟩,(R u126 Z2800 126),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),Z5478,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),Z5698,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,Z3382⟩,⟨⟨(R u93 Z635 93),(R Z5023 u14 14),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1559,Z5986,Z1559,Z1559⟩,(R u121 Z2535 121),Z3690⟩,⟨⟨Z869,Z5311,Z869,Z869⟩,⟨Z1768,(R (R Z6837 u52 52) u116 116),Z1768,Z1768⟩,Z2831,(R Z4069 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4477,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5503,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R Z7815 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z427 65),(R Z4922 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),Z5804,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u112 Z2285 112),Z3488⟩,⟨⟨(R u7 Z714 7),(R Z5046 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1592 93),(R (R Z6162 u52 52) u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2607 u116 116),Z3784⟩,⟨⟨Z909,Z5351,Z909,Z909⟩,⟨Z1816,(R (R Z6899 u52 52) u116 116),Z1816,Z1816⟩,Z2860,(R Z4112 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4203,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5360,Z935,Z935⟩,⟨Z1822,(R (R Z6944 u52 52) u116 116),Z1822,Z1822⟩,Z2866⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4484 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5589,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7829,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u42 Z450 42),(R Z4932 u14 14),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1358,Z5809,Z1358,Z1358⟩,(R (R Z2342 u110 110) u125 125),Z3503⟩,⟨⟨(R u71 Z733 71),(R Z5053 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1604,Z6374,Z1604,Z1604⟩,Z2613,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),Z5404,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1868 u116 116),(R (R Z7285 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2920⟩,⟨⟨(R u7 Z317 7),Z4610,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,Z5639,Z1198,Z1198⟩,(R u102 Z2072 102),Z3256⟩,⟨⟨(R u76 Z526 76),(R Z4954 u14 14),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u84 Z1422 84),(R Z5831 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u112 Z2435 112),Z3550⟩,⟨⟨Z787,Z5238,Z787,Z787⟩,⟨(R u1 Z1672 1),(R (R Z6646 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2741 u54 54) u61 61),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4339 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R Z5446 u45 45),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1953 102),(R (R Z7576 u52 52) u116 116),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),(R Z4641 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),(R Z5681 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u46 (R u42 Z2149 42) 46),Z3341⟩,⟨⟨(R u76 Z590 76),(R Z4989 u14 14),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5864,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z3619⟩,⟨⟨(R u1 Z817 1),(R Z5289 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1728,(R (R Z6791 u52 52) u116 116),Z1728,Z1728⟩,(R u126 (R u102 Z2812 102) 126),(R Z4054 u14 14)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4447,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1103,(R Z5484 u45 45),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z7751 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z369 71),Z4703,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5703,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2241,Z3390⟩,⟨⟨Z679,(R Z5028 u14 14),Z679,Z679⟩,⟨(R u93 Z1580 93),Z6006,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u121 Z2547 121),Z3716⟩,⟨⟨(R u84 Z891 84),Z5321,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R (R (R Z6846 u28 28) u52 52) u116 116),Z1791,Z1791⟩,Z2838,(R Z4076 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4223 u45 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),Z5384,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,(R Z6998 u28 28),Z1831,Z1831⟩,Z2873⟩,⟨⟨(R Z270 u38 38),Z4498,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1165 71),Z5594,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2049,(R (R Z7844 u52 52) u116 116),Z2049,Z2049⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u76 Z477 76),(R Z4936 u14 14),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1365 u28 28),Z5813,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2401,Z3519⟩,⟨⟨(R u71 Z742 71),Z5196,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6486 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2637 u52 52),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z5408,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7409 u52 52) u116 116),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z321 71),(R Z4625 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),Z5645,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u112 Z2076 112),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z573 76),(R Z4961 u14 14),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1427,(R Z5835 u45 45),Z1427,Z1427⟩,Z2440,Z3568⟩,⟨⟨(R u112 Z794 112),Z5249,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u65 Z1694 65),(R (R Z6702 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2758,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),Z5451,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1962 102),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4645 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R Z5685 u45 45),Z1232,Z1232⟩,Z2189,Z3355⟩,⟨⟨(R u76 Z596 76),(R Z4996 u14 14),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5870,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u57 Z2509 57),Z3649⟩,⟨⟨(R u65 Z845 65),Z5299,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z6812,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4058 u14 14)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4455,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1124 u94 94),Z5495,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),Z4715,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5707,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2250,Z3427⟩,⟨⟨(R Z700 u110 110),(R (R Z5033 u14 14) u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1584,Z6074,Z1584,Z1584⟩,Z2556,Z3763⟩,⟨⟨(R u84 Z901 84),Z5326,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1797,(R (R Z6861 u52 52) u116 116),Z1797,Z1797⟩,Z2853,(R Z4098 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),Z5389,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1842 u52 52),(R (R Z7150 u52 52) u116 116),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2877⟩,⟨⟨(R u102 Z289 102),Z4508,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1172 71),Z5619,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2059 102),(R (R Z7851 u52 52) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z491 u106 106),(R (R Z4944 u14 14) u45 45),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1384,(R Z5823 u45 45),Z1384,Z1384⟩,(R Z2426 u48 48),Z3527⟩,⟨⟨(R u71 Z749 71),Z5207,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z6530,Z1640,Z1640⟩,(R Z2662 u116 116),Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4300,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5415,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1900 102),(R Z7450 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z326 71),(R Z4631 u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1215 84),Z5652,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2123 121),Z3318⟩,⟨⟨(R u76 Z581 76),(R Z4965 u14 14),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 Z1431 84),Z5855,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2446,Z3575⟩,⟨⟨(R u112 Z799 112),Z5255,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1701 65),Z6720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2769 u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5475,Z1079,Z1079⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3018⟩,⟨⟨(R u7 Z344 7),Z4679,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),Z5695,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2213,Z3373⟩,⟨⟨(R u93 Z628 93),(R Z5000 u14 14),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5970,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u57 Z2518 57),Z3661⟩,⟨⟨(R u65 Z856 65),Z5307,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u106 106),(R (R Z6827 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2828,(R Z4062 u14 14)⟩⟩,⟨⟨⟨Z194,Z4463,Z194,Z194⟩,⟨(R u7 Z1132 7),Z5499,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z7806 u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z421 65),Z4730,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u94 94),(R Z5793 u45 45),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u112 (R u76 Z2275 76) 112),Z3470⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5043 u14 14),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1589,Z6126,Z1589,Z1589⟩,(R (R Z2584 u52 52) u58 58),Z3780⟩,⟨⟨(R u84 Z905 84),Z5346,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1813,(R (R Z6876 u52 52) u116 116),Z1813,Z1813⟩,Z2857,(R Z4107 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R Z5394 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1846,(R (R Z7170 u52 52) u116 116),Z1846,Z1846⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z294,(R Z4592 u45 45),Z294,Z294⟩,⟨Z1186,(R Z5628 u45 45),Z1186,Z1186⟩,(R u112 (R u102 Z2067 102) 112),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z515 u12 12),(R Z4949 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,(R Z5827 u45 45),Z1391,Z1391⟩,(R u112 Z2431 112),Z3534⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),Z5216,(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6602,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2719,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5435 u45 45),Z1046,Z1046⟩,⟨Z1911,(R (R Z7481 u52 52) u116 116),Z1911,Z1911⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z330 71),(R Z4637 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1221 84),Z5676,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2131 u106 106),Z3326⟩,⟨⟨(R u76 Z586 76),(R Z4985 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u84 Z1435 84),Z5859,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u112 Z2489 112),Z3614⟩,⟨⟨(R u112 (R u76 Z803 76) 112),Z5284,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1712,(R (R Z6762 u52 52) u116 116),Z1712,Z1712⟩,(R u126 Z2803 126),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4434,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5479,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z7743 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),Z4690,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),Z5699,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2237,Z3384⟩,⟨⟨(R u93 Z637 93),(R Z5024 u14 14),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1560,(R Z5990 u28 28),Z1560,Z1560⟩,(R u121 Z2538 121),Z3696⟩,⟨⟨Z873,Z5312,Z873,Z873⟩,⟨Z1770,(R Z6840 u28 28),Z1770,Z1770⟩,Z2832,(R Z4070 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4478,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5504,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R (R Z7817 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z428 65),(R Z4924 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u94 94),Z5805,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u112 (R u76 Z2286 76) 112),Z3489⟩,⟨⟨(R u7 Z716 7),(R Z5047 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1594 93),Z6166,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2608 u116 116),Z3786⟩,⟨⟨Z915,Z5354,Z915,Z915⟩,⟨Z1817,Z6920,Z1817,Z1817⟩,Z2862,(R Z4114 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24744 ok24744)
