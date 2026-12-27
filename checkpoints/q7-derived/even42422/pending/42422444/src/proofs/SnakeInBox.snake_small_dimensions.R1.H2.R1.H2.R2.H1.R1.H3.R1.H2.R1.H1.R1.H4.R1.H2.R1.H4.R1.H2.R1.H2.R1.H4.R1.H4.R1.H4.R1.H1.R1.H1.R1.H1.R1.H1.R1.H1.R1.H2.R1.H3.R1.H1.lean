import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32450 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 126458870415456) (lf 90117)) (node (lf 55528894275589) (lf 139647305891926) (lf 909828289731313684) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 8412724189696705167388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 8486367065097252634678) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7526974222789667537028) (lf 9060024344) (lf 111060607123476) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 94560953106456) (lf 7453340377673756033056) (lf 97318390243469)) (node (lf 6376005711) (lf 954875276826345512) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 918836584336949306) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85771907383428) (lf 327687) (lf 108863060230186) (lf 85771907383428)) (node (lf 101717107957911) (lf 1008916274136809496) (lf 8781695118660283990078) (lf 101717107957911)) (node (lf 6510272597) (lf 8265006130714777223212) (lf 6510272597) (lf 6510272597)) (node (lf 136905708339384) (lf 8265060189303468556360) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4228112411) (lf 1026922978950807610) (lf 6125039685380314759180) (lf 4228112411)) (node (lf 140200551833775) (lf 774704901304713244) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195679) (lf 12482723892) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 1144030862041071700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3318163) (lf 139653412798566) (lf 1597579)) (node (lf 100617059360931) (lf 15033171979) (lf 7010456384819777716246) (lf 100617059360931)) (node (lf 5436416069) (lf 954857684640038952) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 9150503894947532996662) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 123151744958475) (lf 114359276273686) (lf 1433739)) (node (lf 11879702695) (lf 11543085080) (lf 1071957877390688292) (lf 11879702695)) (node (lf 16040714439) (lf 125351037157416) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 8265123232001670463546) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 819742003734659206) (lf 11543085067) (lf 14899675230) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1035944469373550616) (lf 8781650092559614853200) (lf 136902151184567)) (node (lf 8120967241) (lf 8265096202707324796972) (lf 8120967241) (lf 8120967241)) (node (lf 140204310388959) (lf 119860189937736) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 35736342749213) (lf 109960223178824) (lf 7453277316283856453644) (lf 35736342749213)) (node (lf 106115288670369) (lf 1008892084880834588) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321425) (lf 13690830900) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 139652204838996) (lf 3260715) (lf 3260715)))) (node (node (node (lf 882795696851353733) (lf 3457387) (lf 765699905435287584) (lf 882795696851353733)) (node (lf 58827831894059) (lf 1053968765970890854) (lf 8191210135125922136086) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 426024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 8412697182392592056374) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715085) (lf 918820090991050763) (lf 12349341728) (lf 10805715085)) (node (lf 106114751783085) (lf 864791188308672536) (lf 7674737338654227218470) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 15301640232) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 109964048269376) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 125353654517812) (lf 130855172161606) (lf 120409073901723)) (node (lf 102816351084699) (lf 1053962166686400536) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070875) (lf 9371927868729675431980) (lf 14967070875) (lf 14967070875)) (node (lf 3449251) (lf 9150539935839179931724) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454621) (lf 1144026463994478603) (lf 5682272796012252938260) (lf 123708011454621)) (node (lf 15235375299) (lf 8412553052910864777244) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 704564) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 15301640278) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155085) (lf 3219847) (lf 107761535320076) (lf 1155085)) (node (lf 8633913991695816810634) (lf 774704900767711256) (lf 7453250302382673575962) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 102260353220648) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 9371981917422762115126) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161191059) (lf 1144000075715018763) (lf 122056797306916) (lf 14161191059)) (node (lf 12550824083) (lf 12482723864) (lf 8191246178216592326704) (lf 12550824083)) (node (lf 5704933397) (lf 1026915279751774252) (lf 5704933397) (lf 5704933397)) (node (lf 8523800663) (lf 8486484164185122619456) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223397525) (lf 1008906381418037302) (lf 5682272791614206427148) (lf 88521223397525)) (node (lf 96114251527134608856825886) (lf 15704342552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1745101) (lf 139649520484396) (lf 1745101) (lf 1745101)) (node (lf 3211543) (lf 9150611993433217990732) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 119852807929867) (lf 8781343814799604269076) (lf 15235063971)) (node (lf 112713432342661) (lf 8265096193911231774748) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474179749) (lf 15435874356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 9150593986731289870426) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 9150639026026098540640) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1053962166686400523) (lf 7305793440084505690132) (lf 94569074278532)) (node (lf 127007083520195) (lf 9150593952646429409308) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 900819986804178998) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 139275) (lf 100064618266648) (lf 130851816718356) (lf 139275)) (node (lf 95119165653132) (lf 5771690008) (lf 828753601907441700) (lf 95119165653132)) (node (lf 7449731147) (lf 13690830888) (lf 7449731147) (lf 7449731147)) (node (lf 110621361574202983892762670) (lf 112162668904506) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954848892909928580) (lf 136348770959400) (lf 104465416306736) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1144024264971190296) (lf 8781650085962545086532) (lf 101717107859607)) (node (lf 6510272585) (lf 109962706092076) (lf 6510272585) (lf 6510272585)) (node (lf 1040507) (lf 8265096218100487585864) (lf 1040507) (lf 1040507))) (node (node (lf 6375858207) (lf 1116994971498381370) (lf 7674566187574735667212) (lf 6375858207)) (node (lf 9371810785588751548574) (lf 7822194192156302082076) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1144037465621479630) (lf 1053947873035026484) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227941) (lf 8634058127770183745620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 9372063010803357253738) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1117015862219309152) (lf 8191093041535610290198) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 11543085096) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 8634031089679745056822) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 1105944) (lf 87971265249306) (lf 1695879)) (node (lf 12819226795) (lf 112155286732824) (lf 8781695104366632828964) (lf 12819226795)) (node (lf 53331750395977) (lf 136347495612456) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007735) (lf 123157785346106) (lf 1007735) (lf 1007735))) (node (node (lf 2214797333) (lf 100064886702132) (lf 111063425695806) (lf 2214797333)) (node (lf 16644513974) (lf 1144030862041055256) (lf 16644513974) (lf 16644513974)) (node (lf 12691900407449786155080) (lf 116559775957036) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140204243271870) (lf 9150593976835685220424) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 35736342732817) (lf 13422911560) (lf 7305766414088694906892) (lf 35736342732817)) (node (lf 106115221553312) (lf 10469408796) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709957996704) (lf 1008922871206674484) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522861) (lf 1035947767908483158) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3482023) (lf 882796794684669990) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 1144040758518464614) (lf 828750302701420570) (lf 90068884532267570048622602)) (node (lf 129206509461699) (lf 864791188308672552) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355080093896) (lf 9371927874227233570870) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14027071633) (lf 85767678558219) (lf 114359947362336) (lf 14027071633)) (node (lf 97318457409680) (lf 100061329932312) (lf 8191291208715307974694) (lf 97318457409680)) (node (lf 5839167571) (lf 15704342568) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8412634137495366893632) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 139647305891892) (lf 130855440597066) (lf 8043618172539944263818)) (node (lf 102816283967642) (lf 1035951066443415576) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066955) (lf 123156845821996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 1053954470104973388) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079196) (lf 981901273039798283) (lf 6272568606372032331796) (lf 1008911880453079196)) (node (lf 55531042021443) (lf 8412580074508629049372) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 1026940568519524404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 1117019159478976598) (lf 3440955) (lf 3440955)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 127552744914956) (lf 42334217805837)) (node (lf 26941055131685) (lf 900805692213133336) (lf 999900282681540634) (lf 26941055131685)) (node (lf 14027432139) (lf 1116994970222805032) (lf 14027432139) (lf 14027432139)) (node (lf 130857655943338) (lf 136351656640566) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12013756563) (lf 105557411561483) (lf 96768163708966) (lf 12013756563)) (node (lf 1387172460461703188) (lf 954868679756480536) (lf 999903583229689918) (lf 1387172460461703188)) (node (lf 14295916693) (lf 1144008871808237612) (lf 14295916693) (lf 14295916693)) (node (lf 7986667575) (lf 8634085138372831739968) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361549) (lf 12214255627) (lf 8781325796003048243212) (lf 10537361549)) (node (lf 106115691405471) (lf 774704900767809564) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 100061329932340) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 9150639015030982262860) (lf 3490073) (lf 3490073))) (node (node (lf 12013887651) (lf 123154631229526) (lf 7305631310497920057364) (lf 12013887651)) (node (lf 125908377247941) (lf 116558702215196) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 1144042956669141044) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227975) (lf 126458467762266) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 126459138850916) (lf 1335429)) (node (lf 1026915284114751620) (lf 1117012563684425818) (lf 8191246162823429537812) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 126454307012636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 9371846809433940754486) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 109960223064088) (lf 91269531746326) (lf 385031)) (node (lf 4228259887) (lf 136347495235608) (lf 828759099465662500) (lf 4228259887)) (node (lf 14027448523) (lf 1008922871206674472) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485263) (lf 8265096210403906191418) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832447000599) (lf 954857684640038919) (lf 114361021104176) (lf 47832447000599)) (node (lf 105015642742935) (lf 1026932871938015256) (lf 8781560015069509140550) (lf 105015642742935)) (node (lf 5839069209) (lf 8265060173910305767468) (lf 5839069209) (lf 5839069209)) (node (lf 1007725) (lf 981894675970048072) (lf 1007725) (lf 1007725))) (node (node (lf 14966595743) (lf 981890277923356683) (lf 8191102043237306908684) (lf 14966595743)) (node (lf 1581121) (lf 94568469331996) (lf 1581121) (lf 1581121)) (node (lf 1144037465621381278) (lf 109956934729780) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260711) (lf 9150593983432754987092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 747674512212148236) (lf 4630618117)) (node (lf 57727112241189) (lf 1035953267949748324) (lf 7453277321781414592534) (lf 57727112241189)) (node (lf 114362699792580) (lf 105557411659816) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500754985) (lf 981884780365398070) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581133446) (lf 139646432641035) (lf 96767358402586) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 123151745187864) (lf 909828290939273254) (lf 16040583343)) (node (lf 114912858317001) (lf 14630469672) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007715) (lf 9371981919621785370682) (lf 1007715) (lf 1007715))) (node (node (lf 85231410240267290920763402) (lf 112155286732811) (lf 111063828348996) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 126450683002904) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1026915279752052780) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 128656283091016) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 981896874993221643) (lf 7453376395475658784780) (lf 53330676293649)) (node (lf 13356277955) (lf 819740899860201500) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 14227767348) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 1026943867054456918) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106507) (lf 3252619) (lf 82472767504396) (lf 106507)) (node (lf 102815948431523) (lf 1144042956669141003) (lf 7453223280784909303834) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 1026920777309929512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 9150593966940080570422) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 1008892084880637963) (lf 93469494558756) (lf 1543675923)) (node (lf 3691421747) (lf 1035927976698888216) (lf 8781650069469870669862) (lf 3691421747)) (node (lf 6107586627) (lf 17046683688) (lf 6107586627) (lf 6107586627)) (node (lf 958549) (lf 9371864829330008408128) (lf 958549) (lf 958549))) (node (node (lf 18143888236565) (lf 954863182198259723) (lf 130857453863016) (lf 18143888236565)) (node (lf 69823350956091) (lf 1144037459110920216) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 125355869110316) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8634058123372137234508) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1035944471588290644) (lf 8191029990041315360788) (lf 2617548835)) (node (lf 55531042086981) (lf 7822320292945868685340) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1144034160575987764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 1144042956669141078) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000834017453136398098442) (lf 3359103) (lf 87970862596116) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 981870486713761816) (lf 828752502127362080) (lf 26941055082509)) (node (lf 14027432133) (lf 1008911876090232872) (lf 14027432133) (lf 14027432133)) (node (lf 7315742797) (lf 7527136375461634375738) (lf 7315742797) (lf 7315742797))) (node (node (lf 29139004465171) (lf 116553870016523) (lf 108862791794726) (lf 29139004465171)) (node (lf 34638307680279) (lf 1035933474257109016) (lf 1044943977549987910) (lf 34638307680279)) (node (lf 5839151175) (lf 819749695953223724) (lf 5839151175) (lf 5839151175)) (node (lf 17114783975) (lf 126456722931776) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537312397) (lf 918836583665713163) (lf 828747003226963980) (lf 10537312397)) (node (lf 140200686117047) (lf 900805692213231644) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 1116992771199516724) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 9372062994310682837068) (lf 3277083) (lf 3277083))) (node (node (lf 29139809902627) (lf 128649974693899) (lf 6493992585651732906004) (lf 29139809902627)) (node (lf 7822338331541218279556) (lf 1008892084881113116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 7379535399074901999670) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 9150639022727563657306) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 136354743648356) (lf 1335431)) (node (lf 56628540153895) (lf 1026943869671735392) (lf 8560289130689348747284) (lf 56628540153895)) (node (lf 4899528773) (lf 9372062967922403770396) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 8412634131997808754742) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 9328836632) (lf 104463671476246) (lf 1302673)) (node (lf 7449468971) (lf 954857684640038936) (lf 855785095276511268) (lf 7449468971)) (node (lf 13893198023) (lf 1117009263874179112) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696983758) (lf 1026922976333447226) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 819742003734659206) (lf 981879286095626284) (lf 13154844740) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1144026463994478616) (lf 8781650087062056714310) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 9150503889449974857772) (lf 6510256153) (lf 6510256153)) (node (lf 14093884496544902529118) (lf 13422477384) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095703) (lf 12885426187) (lf 7453250294686092181516) (lf 12819095703)) (node (lf 175926222913568) (lf 918820090991247388) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 112155958018100) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 128657088397396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 101165002874900) (lf 13221601413)) (node (lf 1333122667058085924) (lf 15301959780) (lf 999900282413105174) (lf 1333122667058085924)) (node (lf 127557309112516) (lf 5771788328) (lf 127557309112516) (lf 127557309112516)) (node (lf 57731139051561) (lf 1053942375477067830) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5435957261) (lf 819740903416971292) (lf 130852219371546) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 426008) (lf 7305766428382346068006) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 1053965465221333032) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 139650460008506) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 9328836660) (lf 111063962566726) (lf 102815008792731)) (node (lf 11585104749883086422042) (lf 139646433148952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844702937114) (lf 1116987273641639980) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293443) (lf 8412670172889455689804) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919787536) (lf 1026932874555457612) (lf 8191264172823892541452) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 9150404801462079504412) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 123151745466420) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 1117015860944044118) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3449251) (lf 91268860657676) (lf 1155211)) (node (lf 129205167055019) (lf 16644137080) (lf 828755800259641370) (lf 129205167055019)) (node (lf 1679437) (lf 1116992771199516712) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 125356540198966) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5570256915) (lf 1053928081825431563) (lf 107763145932836) (lf 5570256915)) (node (lf 12550856883) (lf 1144014369366392856) (lf 999900283755282474) (lf 12550856883)) (node (lf 14295916691) (lf 918828887084269612) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 981890277923536960) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305635348) (lf 100064886964278) (lf 7231790286609372577804) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 1144039658134208536) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794205) (lf 128654404042796) (lf 1794205) (lf 1794205)) (node (lf 3326223) (lf 9150593979034708475980) (lf 3326223) (lf 3326223))) (node (node (lf 6644097059) (lf 14227767307) (lf 828747003763834900) (lf 6644097059)) (node (lf 125907571876035) (lf 112160655638556) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 1144037459110920244) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 8412724223781565628506) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293049477) (lf 3506559) (lf 12349243412) (lf 95118293049477)) (node (lf 11068532859376786243596) (lf 1053928081825431576) (lf 7453277327278972731424) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 1144019866924613672) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 8486403096093294919738) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 119856096297000) (lf 127554489745446) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 918844280247222296) (lf 1071984267011932264) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 9150404810258172526636) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 136352327729216) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 102263910219834) (lf 7674539165976971395084) (lf 2214846487)) (node (lf 105015911309471) (lf 1008892084880736284) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 102260353220660) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 1035944469373567060) (lf 3440925) (lf 3440925))) (node (node (lf 55528357437477) (lf 1138774) (lf 7453223277486374420500) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 10469687324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798918) (lf 9150422830154240180278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 8486529217773582450784) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 9150621011627589025888) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1008926169741606923) (lf 999900282278887444) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 8486511165991677591580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 105565330604086) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046280383705464964) (lf 9328459800) (lf 114359142055956) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 3489988632) (lf 7674755349754201849888) (lf 96768634470564)) (node (lf 7449747535) (lf 112155958018088) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 8043699252721969889338) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954848892909928580) (lf 1105960) (lf 111062083518506) (lf 954848892909928580)) (node (lf 105015777091751) (lf 1026930672914726936) (lf 7674737355146901635140) (lf 105015777091751)) (node (lf 5839167561) (lf 8412580083304722071596) (lf 5839167561) (lf 5839167561)) (node (lf 16712122552) (lf 8486421118188385828936) (lf 16712122552) (lf 16712122552))) (node (node (lf 6375596059) (lf 1035930178205564986) (lf 6272613637970259607564) (lf 6375596059)) (node (lf 140200551833759) (lf 6715389547731715719196) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 1144016568389681204) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211553) (lf 8265123246295321624660) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3408225) (lf 9372063008604333998182) (lf 1335443)) (node (lf 127005875298467) (lf 15033524320) (lf 8191048005539336503318) (lf 127005875298467)) (node (lf 7047028805) (lf 94563771711528) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 954863182332723254) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 123154631229464) (lf 122055857782806) (lf 1695883)) (node (lf 12819243183) (lf 100059182432280) (lf 8191237164420267802660) (lf 12819243183)) (node (lf 16040845519) (lf 126450683002920) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 8412697184591615311930) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143619768341) (lf 11543863340) (lf 15570763880) (lf 18143619768341)) (node (lf 12886417590) (lf 1053958868151468056) (lf 8781695128555888640080) (lf 12886417590)) (node (lf 6510157849) (lf 8412670155297269645356) (lf 6510157849) (lf 6510157849)) (node (lf 140204310388927) (lf 9371927884122838220872) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 35736342749209) (lf 109960491614280) (lf 882806691430170636) (lf 35736342749209)) (node (lf 106115624272048) (lf 1026906483658752028) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321377) (lf 1117004865827602484) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 9372062998708729348180) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3506539) (lf 101165808181280) (lf 188423)) (node (lf 58827831861283) (lf 15435874315) (lf 6051252716781923729434) (lf 58827831861283)) (node (lf 129206509478091) (lf 136347495333928) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835899593) (lf 8486484158687564480566) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 918820095219302428) (lf 104464342564896) (lf 11879456909)) (node (lf 106114751766673) (lf 900819985864507416) (lf 8191246172719034187814) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 1117018059967332392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023603) (lf 9371846814931498893376) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 126453166161972) (lf 114362765934666) (lf 120409073868947)) (node (lf 104466155454634) (lf 14630469656) (lf 104466155454634) (lf 104466155454634)) (node (lf 14698569931) (lf 8412724198492798189612) (lf 14698569931) (lf 14698569931)) (node (lf 3514795) (lf 1008918473160179788) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454609) (lf 116557292945492) (lf 5903633724897170210836) (lf 123708011454609)) (node (lf 8338874188302428700867) (lf 102265050841116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 136347495612468) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 1144039658134208598) (lf 3522871) (lf 3522871)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 108861046964236) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 85765396856856) (lf 7674611231267590848538) (lf 8633913990596238000266)) (node (lf 12249124497688531386436) (lf 981886979388424232) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129207851638955) (lf 128655075131446) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403111059) (lf 94567328481320) (lf 127554355527716) (lf 10403111059)) (node (lf 837769598262853778) (lf 1144016568389681176) (lf 8781695110963702595632) (lf 837769598262853778)) (node (lf 5704818709) (lf 1053936877918650412) (lf 5704818709) (lf 5704818709)) (node (lf 8523800631) (lf 119859653066816) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805813403) (lf 1026920779927552054) (lf 6272568601973985820684) (lf 10805813403)) (node (lf 96114251522628260181950494) (lf 1144042956669141016) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1745053) (lf 837769590141796404) (lf 1745053) (lf 1745053)) (node (lf 3227927) (lf 9371972922318135263308) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 119856096297046) (lf 6051252713483388846100) (lf 11476983971)) (node (lf 125908377215173) (lf 8412670146501176623132) (lf 125908377215173) (lf 125908377215173)) (node (lf 127558718603460) (lf 1117019159478976564) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195205) (lf 9371954915616207143002) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 136354475212896) (lf 1106053)) (node (lf 125355869642914) (lf 1053962168901124186) (lf 7453367392674450538516) (lf 125355869642914)) (node (lf 927851487757353094) (lf 9371954881531346681884) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805324288199) (lf 8265042165009354391606) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 253969) (lf 100064886702104) (lf 84672461881366) (lf 253969)) (node (lf 96768634421388) (lf 125351036780568) (lf 7010510435711887654948) (lf 96768634421388)) (node (lf 6375989319) (lf 1117004865827602472) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 9150503897146556252218) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 116558702747780) (lf 139647305891880) (lf 107763951239216) (lf 116558702747780)) (node (lf 135802102669479) (lf 954875276826345496) (lf 8781695121958818873412) (lf 135802102669479)) (node (lf 8120967255) (lf 7822338316140471222316) (lf 8120967255) (lf 8120967255)) (node (lf 1007723) (lf 8486457146985404858440) (lf 1007723) (lf 1007723))) (node (node (lf 10805829787) (lf 1144016569262653498) (lf 7674584201973245181964) (lf 10805829787)) (node (lf 9371810785588751483038) (lf 8264916049926136627228) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1008928926708908190) (lf 12885426228) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 119860995244116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3391845) (lf 139654620758136) (lf 1089541)) (node (lf 1035927981531652230) (lf 1144037459110920199) (lf 828755799991205910) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 1116987273641295912) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498697) (lf 116560447045686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 196619) (lf 90170288537626) (lf 1433759)) (node (lf 16040452267) (lf 116553870114840) (lf 7453277330577507614758) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 139646433148968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 125356808634426) (lf 974947) (lf 974947))) (node (node (lf 1261025489527685140) (lf 102263909990452) (lf 114361960628286) (lf 1261025489527685140)) (node (lf 16644571321) (lf 119852807929880) (lf 16644571321) (lf 16644571321)) (node (lf 12691792315561036808216) (lf 9371900847131911159852) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 140204243140798) (lf 9371954905720602493000) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 53330676293661) (lf 954875276826345483) (lf 7453340366678639755276) (lf 53330676293661)) (node (lf 1597507) (lf 1116978477548339228) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1026937269984591924) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1053962166686400598) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3359091) (lf 127555697860712) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 15704342539) (lf 7305631313796454940698) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 900819985864507432) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080077512) (lf 8486511180285328752694) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14027202705) (lf 85771235803164) (lf 122056528871456) (lf 14027202705)) (node (lf 105564995960976) (lf 981884780365135896) (lf 8560226090190170095654) (lf 105564995960976)) (node (lf 6107603027) (lf 1117021358502264872) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 8486421113790339317824) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618171440365453450) (lf 837769595577647158) (lf 122059750096976) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 1053965465221333016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 9150593961442522431532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 13690912844) (lf 3195149) (lf 3195149))) (node (node (lf 8265006124671624773776) (lf 981901276328181844) (lf 7010438369321756573716) (lf 8265006124671624773776)) (node (lf 46734412161093) (lf 8633941003393546321948) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1053962166686400564) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 1144040757645852758) (lf 3506491) (lf 3506491)))) (node (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 130851279847436) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 918820090991050776) (lf 7453340374375221149722) (lf 26941055131661)) (node (lf 114912724082829) (lf 1144016568389681192) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207784521898) (lf 139650191573046) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14161240211) (lf 105562444922920) (lf 12349390886) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 105558888153112) (lf 1044939579503476798) (lf 11363716796102272647188)) (node (lf 117112149942421) (lf 7379517379178834346028) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 123158187999296) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223348365) (lf 12214951990) (lf 6051225687487578062860) (lf 88521223348365)) (node (lf 140200686117051) (lf 85765396955164) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034775) (lf 1008906378532012084) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 9371999943915899535436) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 125353654517846) (lf 7453205263087864905748) (lf 15235113123)) (node (lf 125907840311429) (lf 9150539909450900865052) (lf 125907840311429) (lf 125907840311429)) (node (lf 127558718357668) (lf 16643981364) (lf 127558718357668) (lf 127558718357668)) (node (lf 3260743) (lf 9150621008329054142554) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 9371981942711529554020) (lf 1597573)) (node (lf 125355869642884) (lf 1144034160575987723) (lf 7674755343157132083220) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 128653330300956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7822338321638029361206) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 112159514787864) (lf 93468555034646) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 94561490010136) (lf 7010555471708161441828) (lf 7449485359)) (node (lf 14027448519) (lf 1026937269984591912) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 8412670162993851039802) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84022336846697872777953286) (lf 954857684640038923) (lf 127555160834096) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 1035940071326973976) (lf 8560226107782356140102) (lf 135802505322647)) (node (lf 8120885273) (lf 8412634126500250615852) (lf 8120885273) (lf 8120885273)) (node (lf 208915397509228) (lf 1008916274136924232) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671579287) (lf 1008911876090232843) (lf 828755799320117260) (lf 10671579287)) (node (lf 35738356162593) (lf 819740897712701468) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144036915530023070) (lf 1008916274136809524) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309863) (lf 125358553464916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 792710508485935116) (lf 2483200005)) (node (lf 57727649128487) (lf 1053967664244621323) (lf 8191147084731138834454) (lf 57727649128487)) (node (lf 1044949476249747652) (lf 109955995041832) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273269289) (lf 1008906378532274230) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187857) (lf 85765396856843) (lf 104463939911706) (lf 1187857)) (node (lf 1450033) (lf 125351036878872) (lf 999900283486847014) (lf 1450033)) (node (lf 123709085573321) (lf 1117012562409111592) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007699) (lf 128655343566906) (lf 1007699) (lf 1007699))) (node (node (lf 85232590831888008332066826) (lf 116553870114827) (lf 114362363281476) (lf 85232590831888008332066826)) (node (lf 11585104751532957909034) (lf 128649974693912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 50033349713947) (lf 1035922479141011500) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 136352864600136) (lf 3195139) (lf 3195139))) (node (node (lf 87045020344130017658339344) (lf 981896878281670732) (lf 8191246158425383026700) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 8043600157037493141532) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1117009263874179124) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 1035951066443415638) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3375481) (lf 84671790792716) (lf 221195)) (node (lf 129204227498147) (lf 1144042957541720170) (lf 828753601236353050) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 1035927976698888232) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609034) (lf 9371954895824997842998) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1812111379) (lf 1008892087766876188) (lf 96768029491236) (lf 1812111379)) (node (lf 3959857203) (lf 1053942375476805656) (lf 7453277332776530870314) (lf 3959857203)) (node (lf 6107586579) (lf 1144050653250650152) (lf 6107586579) (lf 6107586579)) (node (lf 958517) (lf 954868679890862144) (lf 958517) (lf 958517))) (node (node (lf 18143888236557) (lf 954863185889493046) (lf 5534689831825006821388) (lf 18143888236557)) (node (lf 35738356211759) (lf 1035953265466703896) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843419) (lf 9150611975841031946284) (lf 1843419) (lf 1843419)) (node (lf 3244303) (lf 119860458373196) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1053958868151468043) (lf 8781325800401094754324) (lf 2885984291)) (node (lf 55531042021381) (lf 7822338307344378200092) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304280612) (lf 1026943867054456884) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 16643981398) (lf 3309887) (lf 3309887)))) (node (node (node (lf 95117487743109) (lf 3383707) (lf 90169885884436) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 1008892084880637976) (lf 7453223284083444187168) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 1026926274868150312) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 864793388808405050) (lf 7315742765) (lf 7315742765))) (node (node (lf 29139004497941) (lf 116557561364520) (lf 111061815083046) (lf 29139004497941)) (node (lf 34638307581975) (lf 1053947873035026456) (lf 1071965575314260038) (lf 34638307581975)) (node (lf 6376054855) (lf 8264961094718503436332) (lf 6376054855) (lf 6376054855)) (node (lf 17114783927) (lf 9371981922920320254016) (lf 17114783927) (lf 17114783927))) (node (node (lf 720662262378037388) (lf 954865381221548043) (lf 7010456379322219577356) (lf 720662262378037388)) (node (lf 140200686117039) (lf 954848888546983964) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 1144014369366392884) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 981901273039814740) (lf 3293467) (lf 3293467))) (node (node (lf 29140078338083) (lf 128652189450326) (lf 828752501322055700) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 1026906483659030556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 837769592020877366) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 9371999951612480929882) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 139653278580836) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1053965465221333003) (lf 8781650059574266019860) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 819749693805658152) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 8486421108292781178934) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 119852807421963) (lf 107762206408726) (lf 1433745)) (node (lf 4228243495) (lf 94563771711512) (lf 891813892295540772) (lf 4228243495)) (node (lf 14966972619) (lf 1144030862041055272) (lf 14966972619) (lf 14966972619)) (node (lf 1144045712696983726) (lf 1035930175722405946) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86871553228934) (lf 1035922481624170540) (lf 13289062470) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 116554004594712) (lf 8781695123058330501190) (lf 9076626847213796245654)) (node (lf 8120868937) (lf 9371864818334892130348) (lf 8120868937) (lf 8120868937)) (node (lf 14093884496544902529086) (lf 1117002666804428872) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966579351) (lf 1116998270033264704) (lf 7674611223571009454092) (lf 14966579351)) (node (lf 106115691389105) (lf 954848888547082268) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1008918473160097844) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 9150639019429028773972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 1044916485665652756) (lf 11074183301)) (node (lf 1333122667527872548) (lf 1117018061242564708) (lf 1044936278686892054) (lf 1333122667527872548)) (node (lf 1663051) (lf 119852807651368) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 12214517814) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288604689) (lf 837755296490422283) (lf 90170691190816) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 136347495333912) (lf 8560145025396877279270) (lf 11215841098488869093392)) (node (lf 1008921229322191048) (lf 15033172008) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 679987) (lf 9372062984415078187066) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 119852807651339) (lf 114362497499206) (lf 102814874558611)) (node (lf 105015911276715) (lf 1008926169741606936) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388194831515674) (lf 1144008871808516140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3318163) (lf 8486457149184428113996) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 1053954472319729740) (lf 8781559983183671934988) (lf 106113677910173)) (node (lf 14161600707) (lf 7527109337371195686940) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 125351037157428) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 1144037459110920278) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1269899) (lf 3473785) (lf 93467883945996) (lf 1269899)) (node (lf 129205167022243) (lf 17046683659) (lf 7010528444612839030810) (lf 129205167022243)) (node (lf 44535388921925) (lf 1144014369366392872) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176132714901618730) (lf 9371972910223507357750) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 10134659219) (lf 1053928084040663068) (lf 108862657576996) (lf 10134659219)) (node (lf 12282388643) (lf 864793387331960856) (lf 8781695107665167712298) (lf 12282388643)) (node (lf 981901281160872082) (lf 954857684640104492) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 1053947873035206720) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305635340) (lf 981884780365135883) (lf 7305577262904345001996) (lf 1279039888305635340)) (node (lf 34638576148511) (lf 1053968763756265496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843413) (lf 9150638997438796218412) (lf 1843413) (lf 1843413)) (node (lf 3195157) (lf 8486529206778466173004) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 14228217940) (lf 7305604288900155785236) (lf 11208532131)) (node (lf 125907840311491) (lf 9150503880653881835548) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 15301640244) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 8486511200076538052698) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835717) (lf 3539327) (lf 104463537258516) (lf 112711552835717)) (node (lf 97318390292645) (lf 10469212184) (lf 909828290536620064) (lf 97318390292645)) (node (lf 1695823) (lf 918844280247222312) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 109963645616186) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 123151745089547) (lf 130853024677926) (lf 83417800140907063963435012)) (node (lf 11437512780695877238806) (lf 954873077803057176) (lf 8191246185913173721150) (lf 11437512780695877238806)) (node (lf 52232641470487) (lf 8043618180232095678508) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693419988264583272) (lf 139650862661696) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4228128799) (lf 981886979388424203) (lf 8191048000041778364428) (lf 4228128799)) (node (lf 140200551866551) (lf 1026906483658653724) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658223678075989245982) (lf 981886979388424244) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473693) (lf 1053958868151484500) (lf 3473693) (lf 3473693))) (node (node (lf 55528894308389) (lf 136348770959446) (lf 8191093040436098662420) (lf 55528894308389)) (node (lf 1630279) (lf 1144000075715493916) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 7379562420672666271798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 125359358771296) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286731) (lf 3424597) (lf 9371981940512506298464) (lf 286731)) (node (lf 125905692565667) (lf 1008926172627337306) (lf 1071957876316946452) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 8634085118581622439964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 9150449851752004452406) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980976582794) (lf 94567328481304) (lf 122055723565076) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 112155286634520) (lf 8191291205416773091360) (lf 792728653582860428)) (node (lf 5302214727) (lf 1008918473160097832) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 8265060181606887161914) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 116558702747794) (lf 327691) (lf 122057199960106) (lf 116558702747794)) (node (lf 105015777091735) (lf 13422362648) (lf 8560181070686570725444) (lf 105015777091735)) (node (lf 8120885333) (lf 8633941012189639344172) (lf 8120885333) (lf 8120885333)) (node (lf 136905708339384) (lf 112163608428616) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4228112407) (lf 12482723851) (lf 7305631306099873546252) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 7084324429206577840156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202833862815) (lf 918839882200645684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 8412697198885266473044) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3490145) (lf 136355146301546) (lf 1597587)) (node (lf 819750800901554310) (lf 1117015860944044039) (lf 8191075027137100775446) (lf 819750800901554310)) (node (lf 7047094345) (lf 1008900880973791272) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 8043735279319965663286) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 126452897726488) (lf 127553416003606) (lf 1302663)) (node (lf 16040468655) (lf 105557411659800) (lf 8191246171619522560036) (lf 16040468655)) (node (lf 1712209) (lf 128649974693928) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 8634058113476532584506) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 1116987274916986924) (lf 15973417070) (lf 1677910037)) (node (lf 136352328261814) (lf 14227767320) (lf 8781695136252470034526) (lf 136352328261814)) (node (lf 8120967193) (lf 8486457131592242069548) (lf 8120967193) (lf 8120967193)) (node (lf 140203773386943) (lf 8486511190180933402696) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342732825) (lf 1008916276754251848) (lf 909828289194442764) (lf 35736342732825)) (node (lf 106115624272032) (lf 1035913683047710748) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025113761) (lf 116554004594740) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 1008926169741606998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3285391) (lf 792723702625468452) (lf 319495)) (node (lf 90067113590792198824411146) (lf 15436177510) (lf 6125039693076896153626) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 139646432870440) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355080093924) (lf 119858981978166) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14026940557) (lf 954848888546885643) (lf 108862389141536) (lf 14026940557)) (node (lf 864788446912544912) (lf 918834384642424856) (lf 8560199068592405823526) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 1144039658134208552) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 7822338327135587500096) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 425995) (lf 122059347443786) (lf 6862900449933387776138)) (node (lf 104466155454618) (lf 1144034160575987736) (lf 104466155454618) (lf 104466155454618)) (node (lf 14698569883) (lf 8486511174787770613804) (lf 14698569883) (lf 14698569883)) (node (lf 3547567) (lf 1026932871938097228) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 116554004594699) (lf 6051207677487115059220) (lf 864779649745649808)) (node (lf 1613893) (lf 7527136358968959959068) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 139646433148980) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 1053968763756265558) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 111060070252556) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 819740897712504856) (lf 7453277323980437848090) (lf 8633913991695749628042)) (node (lf 12249124496039062568972) (lf 1026922976333217832) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857656139978) (lf 9150639002936354357302) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12013723795) (lf 9328558120) (lf 130852890460196) (lf 12013723795)) (node (lf 29140480991253) (lf 900825483422728216) (lf 891817192172601406) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 11543150636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 9371927879724791709760) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 1035927979182309430) (lf 7010438364923710062604) (lf 86322065875085)) (node (lf 106115691405495) (lf 16643981336) (lf 106115691405495) (lf 106115691405495)) (node (lf 1679517) (lf 918834384642424884) (lf 1679517) (lf 1679517)) (node (lf 3277079) (lf 126457528238156) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 123154362794070) (lf 6125039689778361270292) (lf 12013854883)) (node (lf 117111478853765) (lf 8486457122796149047324) (lf 117111478853765) (lf 117111478853765)) (node (lf 127558718603428) (lf 15704342580) (lf 127558718603428) (lf 127558718603428)) (node (lf 3162439) (lf 125358956118106) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 139653010145376) (lf 1138821)) (node (lf 1026915284114751620) (lf 14630469643) (lf 7674728321559367811092) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 125354795368476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 8486403093894271664182) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385041) (lf 102263909990424) (lf 87970996813846) (lf 385041)) (node (lf 3288719403) (lf 128649974317080) (lf 6494019616045590200356) (lf 3288719403)) (node (lf 7449731143) (lf 116554004594728) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 954865381355978810) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 94561490010123) (lf 108863462883376) (lf 30238247673875)) (node (lf 135802102669463) (lf 112155958018072) (lf 8191264204709729747014) (lf 135802102669463)) (node (lf 6510272537) (lf 918828887755554860) (lf 6510272537) (lf 6510272537)) (node (lf 1007707) (lf 116561655005256) (lf 1007707) (lf 1007707))) (node (node (lf 10805829783) (lf 954868679756480523) (lf 8191093036038052151308) (lf 10805829783)) (node (lf 9371810785588483047582) (lf 8412490002516081475612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621479582) (lf 918844280247222324) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211559) (lf 9371927890719907987540) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 13556949066) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1144037459110920203) (lf 828759098526138390) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 1144008871808172072) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 9150539923744552026166) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 1138712) (lf 91269800181786) (lf 1695903)) (node (lf 12819226791) (lf 5771788312) (lf 8781442903887011250214) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 1008926169741606952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 9371972912422530613306) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 105557411659787) (lf 122058542137406) (lf 1269787)) (node (lf 1531963) (lf 123151745466392) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 981879282807259180) (lf 1794139) (lf 1794139)) (node (lf 140203706269886) (lf 125357748158536) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 35736342700049) (lf 954875280517398604) (lf 8191210129628363997196) (lf 35736342700049)) (node (lf 4765294659) (lf 1144000075715215388) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1035944469373550644) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 14630469718) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3391859) (lf 1071978764957499486) (lf 1630343)) (node (lf 102816082665643) (lf 15704612970) (lf 7453205266386399789082) (lf 102816082665643)) (node (lf 129207314768067) (lf 954863182198259752) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 8634085132875273601078) (lf 1925227) (lf 1925227))) (node (node (lf 936845490254913676) (lf 981870486713761803) (lf 127554087092256) (lf 936845490254913676)) (node (lf 105564995944592) (lf 1008906378532012056) (lf 8781587019075087368230) (lf 105564995944592)) (node (lf 5704933395) (lf 1144042956669141032) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 8633995066380284166208) (lf 991349) (lf 991349))) (node (node (lf 8043618172539877081226) (lf 918834384642424843) (lf 127557308317776) (lf 8043618172539877081226)) (node (lf 1564735) (lf 15033171992) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 9371954890327439704108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 1117004865827684428) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079184) (lf 1008922874092453972) (lf 7231799298206673846292) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 105563585773596) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 14630469684) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 15704342614) (lf 3522875) (lf 3522875)))) (node (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 82473304375316) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 954848888546885656) (lf 8191210137324945391642) (lf 24741897609229)) (node (lf 13758980293) (lf 918839882200645672) (lf 13758980293) (lf 13758980293)) (node (lf 1071985919098699946) (lf 9372062982216054931510) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7748434236364146507923) (lf 112155286634507) (lf 104464745218086) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 1008911876090232856) (lf 1071961177267748926) (lf 1387172460461588500)) (node (lf 14295802005) (lf 7527091331768779194412) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 125357211287616) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805813397) (lf 1116992772475125814) (lf 6125012663782550487052) (lf 10805813397)) (node (lf 106115691372719) (lf 819740897712603164) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034767) (lf 1026920777309929524) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 136353133035596) (lf 3195163) (lf 3195163))) (node (node (lf 8338730055520019054755) (lf 126452897726550) (lf 7674566191972782178324) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 9371900838335818137628) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 17046683700) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 9371981937213971415130) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 128658162139236) (lf 1138823)) (node (lf 1368103) (lf 1144034161448697946) (lf 8560199058696801173524) (lf 1368103)) (node (lf 1646665) (lf 136349911810076) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 918834385313693750) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 116557561364504) (lf 96767089967126) (lf 1187979)) (node (lf 3154468903) (lf 864785690750451736) (lf 7305703376888051138596) (lf 3154468903)) (node (lf 14966989007) (lf 1053958868151468072) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 8634031091878768312378) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84023517438318590189256710) (lf 954857688331354156) (lf 130853695766576) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 1053954470104891416) (lf 8781587036667273412678) (lf 7010591510958326464662)) (node (lf 6510256201) (lf 8633995055385167888428) (lf 6510256201) (lf 6510256201)) (node (lf 2089087) (lf 1035937872303800392) (lf 2089087) (lf 2089087))) (node (node (lf 12819095707) (lf 1026926277485690944) (lf 7010528436916257636364) (lf 12819095707)) (node (lf 175926223028272) (lf 864776894657495068) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 13422362676) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 126458065109076) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 720657312494387220) (lf 10000375941)) (node (lf 57727649128485) (lf 15301640199) (lf 855785094336987158) (lf 57727649128485)) (node (lf 127556839325892) (lf 112155286732840) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500738633) (lf 1026920777310191670) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731789) (lf 85771235524636) (lf 108861986488346) (lf 2214731789)) (node (lf 35737416605737) (lf 126450682724376) (lf 1044936279760633894) (lf 35737416605737)) (node (lf 123709085556937) (lf 1144034160575987752) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007667) (lf 9371999934020294885434) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957989897477251082) (lf 116557561364532) (lf 122058944790596) (lf 85232590957989897477251082)) (node (lf 11585104751532957909018) (lf 704536) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002698) (lf 1053936877918928940) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227907) (lf 139651399532616) (lf 3227907) (lf 3227907))) (node (node (lf 87046200935750735069642768) (lf 1008918473160097803) (lf 8781541968785162420236) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 8264961085922410414108) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 1144030862041055284) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 1053965465221333078) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352267) (lf 3408249) (lf 87970325725196) (lf 352267)) (node (lf 129205167038635) (lf 16644104312) (lf 7453232287984164061210) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 1053942375476805672) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609002) (lf 8486529194683838267446) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5570207763) (lf 1026906486276390940) (lf 12349374500) (lf 5570207763)) (node (lf 3557187603) (lf 12214255640) (lf 855785095679164458) (lf 3557187603)) (node (lf 14698586323) (lf 819749693805723692) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 8043735284817523802176) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 100064618528822) (lf 6051198665889813790732) (lf 15944730714125)) (node (lf 35738356211743) (lf 1053967664244621336) (lf 35738356211743) (lf 35738356211743)) (node (lf 1794261) (lf 9371972904725949218860) (lf 1794261) (lf 1794261)) (node (lf 3260687) (lf 8634085144969901506636) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1053958870366240852) (lf 6051225691885624573972) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 918820091662532636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 15033172020) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 17046683734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 91269397528596) (lf 95118293082253)) (node (lf 11068532859376786292772) (lf 1026906483658555416) (lf 8191093047033168429088) (lf 11068532859376786292772)) (node (lf 14027432077) (lf 12885426216) (lf 14027432077) (lf 14027432077)) (node (lf 7315693645) (lf 8486367067296275890234) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190542357) (lf 9060401192) (lf 114360350015526) (lf 46731190542357)) (node (lf 65425170161687) (lf 12885426200) (lf 999913478834339920) (lf 65425170161687)) (node (lf 7986733143) (lf 8412535047308448284716) (lf 7986733143) (lf 7986733143)) (node (lf 16577781943) (lf 128655746220096) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 954865384912748602) (lf 7305604284502109274124) (lf 1302559)) (node (lf 140200686117023) (lf 85767678656540) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909938767) (lf 918836583665713204) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 1008922871206690900) (lf 3375389) (lf 3375389))) (node (node (lf 55528894275619) (lf 1106006) (lf 7010501419716539875348) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 1035913683047989276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 8486340043499488362550) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342667) (lf 136354072559706) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3211615) (lf 128658296356966) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1053965467436007520) (lf 8781695095570539806740) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 864785690750451752) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 8633995060882726027318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 119856096296984) (lf 108861718052886) (lf 1695889)) (node (lf 7449600047) (lf 1008900880973791256) (lf 999900283352629284) (lf 7449600047)) (node (lf 16040714443) (lf 119852807929896) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 12482953274) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100065692762246) (lf 1053936880133685292) (lf 13557497930) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 981901273039798296) (lf 8781650089261079969866) (lf 9076653869361651826838)) (node (lf 5704851481) (lf 954857684774584364) (lf 5704851481) (lf 5704851481)) (node (lf 14093884496544902398014) (lf 1144024264971305032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841503) (lf 1144019866924613643) (lf 8191120057635816423436) (lf 14966841503)) (node (lf 106115691389089) (lf 85767678754844) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 1026932871938015284) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 9371999948313946046548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 765696606900404250) (lf 13221666949)) (node (lf 1400875) (lf 1144039658134208523) (lf 1071957876451164182) (lf 1400875)) (node (lf 58829979623499) (lf 123151745187880) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 1116992771199778870) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 837755301926486044) (lf 91270202834976) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 139646432870424) (lf 8781505954281794551846) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 1117015860944044072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111830139851395718072385586) (lf 7822320312737077985344) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 119856096297012) (lf 122059079008326) (lf 120409073885339)) (node (lf 105015911276699) (lf 1026940568519524376) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 8265123224305089069100) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 8634031101774372962380) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454623) (lf 13690830859) (lf 8781650055176219508748) (lf 123708011454623)) (node (lf 15235342531) (lf 837755298369716252) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 126450683002932) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 1035953265466703958) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1400971) (lf 3539321) (lf 96766418878476) (lf 1400971)) (node (lf 6862972516324592599178) (lf 17046790270) (lf 7231889373497756303386) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 864793387331960872) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 126456051843126) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403094675) (lf 10469212171) (lf 111061680865316) (lf 10403094675)) (node (lf 12282388627) (lf 1026922976333217816) (lf 855785096081817648) (lf 12282388627)) (node (lf 1744981) (lf 94563771777068) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 12885606464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279038238836817932) (lf 981884783653765174) (lf 7453151215494289850380) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 15435874328) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843405) (lf 9371999926323713490988) (lf 1843405) (lf 1843405)) (node (lf 3277077) (lf 8634103159368411021388) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 1117009265149542484) (lf 7674539170375017906196) (lf 11476967587)) (node (lf 125908377182403) (lf 954848888681562140) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 1117018059967332404) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 8634085152666482901082) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552966797) (lf 136348770959367) (lf 107762072190996) (lf 112711552966797)) (node (lf 97318390292621) (lf 1116978477548142616) (lf 999900283084193824) (lf 97318390292621)) (node (lf 5436465227) (lf 954873077803057192) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 9371846811632964010042) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980732527781374738436) (lf 125353654517800) (lf 96768432144426) (lf 83418980732527781374738436)) (node (lf 105015777091763) (lf 109956934729752) (lf 8560181067388035842110) (lf 105015777091763)) (node (lf 47834326425623) (lf 102266124582956) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 7822338331533634011208) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375612447) (lf 1008908580441292858) (lf 8781343810401557757964) (lf 6375612447)) (node (lf 140200551866543) (lf 10469310492) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 1026922976333217844) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 14227783764) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338053) (lf 139646433148935) (lf 8560027921910960783380) (lf 29140078338053)) (node (lf 56630687899719) (lf 8265123215508996046876) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 7527136373262611120182) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211601) (lf 9371972933313251541088) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 128657893703776) (lf 286739)) (node (lf 125905692565637) (lf 1026940568519524363) (lf 8781505944386189901844) (lf 125905692565637)) (node (lf 113812943986883) (lf 123155772080156) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 7527172402059630149686) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046286980775231620) (lf 9328558104) (lf 127553281785876) (lf 7527046286980775231620)) (node (lf 96768634470540) (lf 116553870016536) (lf 6494001601647080685604) (lf 96768634470540)) (node (lf 6375989323) (lf 1026932871938015272) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 8412634134196832010298) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 116558232961156) (lf 1138728) (lf 12349472816) (lf 116558232961156)) (node (lf 135802505339063) (lf 1117002666804314136) (lf 8560226106682844512324) (lf 135802505339063)) (node (lf 5839167513) (lf 105564659515436) (lf 5839167513) (lf 5839167513)) (node (lf 16712007864) (lf 954873077937373256) (lf 16712007864) (lf 16712007864))) (node (node (lf 6375596055) (lf 12483387450) (lf 7453205258689818394636) (lf 6375596055)) (node (lf 9371810785588751548590) (lf 7527046286976412385308) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202699612319) (lf 1026926274868150324) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293473) (lf 8486484175180238897236) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597603) (lf 3514795) (lf 139653681234026) (lf 1597603)) (node (lf 1035923583015338118) (lf 1117015860944044043) (lf 6493992586751244533782) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1026915279751708712) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8265096208204882935862) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 126453166161944) (lf 130851950936086) (lf 1433735)) (node (lf 11745452199) (lf 109955995041816) (lf 8191291207615796346916) (lf 11745452199)) (node (lf 53331750412365) (lf 704552) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 9371927876426256826426) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 1144008872681259052) (lf 108864402407486) (lf 2214797335)) (node (lf 136352328261814) (lf 1117009263874179096) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120770585) (lf 8634031084182186917932) (lf 8120770585) (lf 8120770585)) (node (lf 140204243271902) (lf 123158724870216) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 53328528777241) (lf 13422878792) (lf 999900281742016524) (lf 53328528777241)) (node (lf 106115624206496) (lf 1053928081825628188) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101206689) (lf 981901273039798324) (lf 15101206689) (lf 15101206689)) (node (lf 3457325) (lf 1026940568519524438) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3309935) (lf 101166076616740) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1117019160754192486) (lf 6272613645666841002010) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 837769590141796392) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108541542600) (lf 9150566945342316298294) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879587985) (lf 954848892238331932) (lf 111061412429856) (lf 11879587985)) (node (lf 105564995961004) (lf 954863182198259736) (lf 8781559997477323096102) (lf 105564995961004)) (node (lf 1728595) (lf 15435874344) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 918839882871832640) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 1138740) (lf 127556905664586) (lf 8043492070650799079562)) (node (lf 104466155389082) (lf 1026943867054456856) (lf 104466155389082) (lf 104466155389082)) (node (lf 14698504347) (lf 8634085127377715462188) (lf 14698504347) (lf 14698504347)) (node (lf 3383707) (lf 1035940071327055948) (lf 3383707) (lf 3383707))) (node (node (lf 1008894837821505680) (lf 116557561380948) (lf 6124994653782087483412) (lf 1008894837821505680)) (node (lf 55530505150531) (lf 864776896133988380) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 1008926169741606964) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 15435874390) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42333143932933) (lf 3416479) (lf 114358605185036) (lf 42333143932933)) (node (lf 1417261) (lf 837755296490422296) (lf 855785094605422618) (lf 1417261)) (node (lf 114912724082885) (lf 12482723880) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139946) (lf 9371999931821271629878) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161207443) (lf 102263909990440) (lf 93469628776486) (lf 14161207443)) (node (lf 1387172460461703204) (lf 918839882200645656) (lf 909831590682116158) (lf 1387172460461703204)) (node (lf 14295916741) (lf 1116987273641361452) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 8412724209487914467392) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361557) (lf 1053942377691824182) (lf 7453160222693544607756) (lf 10537361557)) (node (lf 106115691405487) (lf 17046683672) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008926177527169180) (lf 954863182198259764) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3293463) (lf 128656551526476) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 123151745466379) (lf 6493974571253223391252) (lf 15235080355)) (node (lf 125907571875973) (lf 8634031075386093895708) (lf 125907571875973) (lf 125907571875973)) (node (lf 1044961022799544484) (lf 1117021358502264884) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211591) (lf 9371972930014716657754) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 9372063005305799114848) (lf 1204357)) (node (lf 125355399856260) (lf 14630871130) (lf 8191237155624174780436) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 9371972895929856196636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 109963377180726) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 105557411430411) (lf 90170020102166) (lf 385035)) (node (lf 3288719399) (lf 327704) (lf 7674611236765148987428) (lf 3288719399)) (node (lf 7449862223) (lf 981901273039798312) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 8043735281518988918842) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 819749693805658123) (lf 111062486171696) (lf 30238650343447)) (node (lf 105015642841239) (lf 1008918473160097816) (lf 8560199086184591867974) (lf 105015642841239)) (node (lf 8120885321) (lf 8043699245025388494892) (lf 8120885321) (lf 8120885321)) (node (lf 1007675) (lf 9371900862525073948744) (lf 1007675) (lf 1007675))) (node (node (lf 12819112095) (lf 105558888153099) (lf 7453232280287582666764) (lf 12819112095)) (node (lf 9371806279240076607646) (lf 8486276978811053899804) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161129118) (lf 954873077803057204) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227943) (lf 123159530176596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 13556998218) (lf 2483134469)) (node (lf 26940786663461) (lf 1144037459983581280) (lf 7305703369191469744150) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 100059182432296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755017) (lf 9371900852629469298742) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 139646432641031) (lf 93468823470106) (lf 1695919)) (node (lf 16040452263) (lf 119852807651352) (lf 891813892429758502) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1053962166686400552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 126456320278586) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 105562444922932) (lf 108864805060676) (lf 50031738724379)) (node (lf 34638576050203) (lf 125351037157400) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1008900880974135340) (lf 52232909905995) (lf 52232909905995)) (node (lf 1148553160883421374) (lf 126457259802696) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53330676293657) (lf 112159514869836) (lf 7674728317161321299980) (lf 53330676293657)) (node (lf 5033746499) (lf 7822239228152575868956) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1053958868151468084) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 1144034160575987798) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3424627) (lf 81373255860236) (lf 1138699)) (node (lf 129204361732267) (lf 1117021359777448042) (lf 7674566195271317061658) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 100061329932328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076801099) (lf 123157516910646) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1204243) (lf 981870490002604060) (lf 91270471270436) (lf 1204243)) (node (lf 1466419) (lf 1026920777309929496) (lf 8560289140584953397286) (lf 1466419)) (node (lf 6107619411) (lf 16643981352) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 112163071557696) (lf 958565) (lf 958565))) (node (node (lf 1286173) (lf 954863185621057590) (lf 130856782774366) (lf 1286173)) (node (lf 35738356244535) (lf 1117015860944044056) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 8634103141776224976940) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 1144026463994560588) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453062800) (lf 1026937269984591883) (lf 7305586274501646270484) (lf 1008911880453062800)) (node (lf 55531042054213) (lf 7527172387765978988572) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 1117012562409111604) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211583) (lf 1117021358502264918) (lf 3211583) (lf 3211583)))) (node (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 84672327663636) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 85767678558232) (lf 8191264180520473935898) (lf 59926403964941)) (node (lf 112713566560397) (lf 954868679756480552) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 7379562422871689527354) (lf 7315742821) (lf 7315742821))) (node (node (lf 1220629) (lf 116557292929064) (lf 107763280150566) (lf 1220629)) (node (lf 1499191) (lf 1026926274868150296) (lf 999907981276201030) (lf 1499191)) (node (lf 117112082825364) (lf 7822239236948668891180) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130743) (lf 9371972915721065496640) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805813389) (lf 900822189384204346) (lf 6272586616372495335436) (lf 10805813389)) (node (lf 106115691372703) (lf 864776894657396764) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 12214255668) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 139651667968076) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 126453166162006) (lf 6125057704176870785044) (lf 1351717)) (node (lf 8412670172896167502018) (lf 981870486714236956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 1144050653250650164) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 128657491050586) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 9371999957110039068772) (lf 1204359)) (node (lf 56627600613411) (lf 1026943867054456843) (lf 8781559987581718446100) (lf 56627600613411)) (node (lf 44535120453701) (lf 139648446742556) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 8265060179407863906358) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 9060401176) (lf 12349259798) (lf 1187975)) (node (lf 4228243499) (lf 918828887084204056) (lf 7674638258362913259556) (lf 4228243499)) (node (lf 16040730831) (lf 14227767336) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 116560715481146) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517546408279781031942) (lf 94567328825388) (lf 12752191550) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 13690830872) (lf 8560289158177139441734) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 112161729380396) (lf 8120967253) (lf 8120967253)) (node (lf 69826438225983) (lf 1053952271081717832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 1035933476740448320) (lf 7305676342096147333132) (lf 14966579355)) (node (lf 175926223028256) (lf 900805692213329948) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338129) (lf 954875276826345524) (lf 6510338129) (lf 6510338129)) (node (lf 3424553) (lf 9150621005030519259220) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3408231) (lf 792714906532446228) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 15301640203) (lf 909828289865531414) (lf 10920940892388331929636)) (node (lf 127557309112518) (lf 116553870114856) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500738601) (lf 1035927976699150390) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 819740897712504843) (lf 111061009776666) (lf 3288473613)) (node (lf 35737416572945) (lf 128649974415384) (lf 1071957877524906022) (lf 35737416572945)) (node (lf 114912724066449) (lf 1026943867054456872) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 136351925076026) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897410068490) (lf 5771788299) (lf 127556503011396) (lf 85232590957989897410068490)) (node (lf 11585104751532957843482) (lf 136347495612440) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844703002650) (lf 11543429164) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260675) (lf 954875276960628812) (lf 3260675) (lf 3260675))) (node (node (lf 87046201075363972919820304) (lf 1008918476045942860) (lf 7674755338759085572108) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 100066027552796) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 119852807929908) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 15033172054) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614411) (lf 3424633) (lf 90169349013516) (lf 614411)) (node (lf 102816082649251) (lf 16643981323) (lf 6494019610548032061466) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 12214255656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261412394) (lf 8634103147273783115830) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812127763) (lf 1035913685531148316) (lf 104464611000356) (lf 1812127763)) (node (lf 3959873587) (lf 1116992771199516696) (lf 909828291207708714) (lf 3959873587)) (node (lf 14295916739) (lf 864785690750517292) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 116561118134336) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 100061329932299) (lf 6124985642184786214924) (lf 18143888187405)) (node (lf 69823350956087) (lf 15301640216) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794253) (lf 126455380754476) (lf 1794253) (lf 1794253)) (node (lf 3293455) (lf 123158993305676) (lf 3293455) (lf 3293455))) (node (node (lf 3422871587) (lf 14228185172) (lf 6125012668180596998164) (lf 3422871587)) (node (lf 117111478853827) (lf 8265060165114212745244) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 1117015860944044084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 1144050653250650198) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552868493) (lf 3473791) (lf 96766955749396) (lf 112711552868493)) (node (lf 11068532859376786292748) (lf 1035913683047514136) (lf 828753601639006240) (lf 11068532859376786292748)) (node (lf 13758931085) (lf 1116998268757737512) (lf 13758931085) (lf 13758931085)) (node (lf 7315693613) (lf 105565599039546) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 5771689995) (lf 122056931524646) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 1144019866924613656) (lf 1044957171689521246) (lf 11437512784544503578662)) (node (lf 6376054807) (lf 100067101294636) (lf 6376054807) (lf 6376054807)) (node (lf 1144050661371723958) (lf 9371999937318829768768) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214846491) (lf 102260353220619) (lf 7453178237092054122508) (lf 2214846491)) (node (lf 105015911309487) (lf 981870486713860124) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 954865381221548084) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391773) (lf 1026937269984608340) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 704523) (lf 7305649324896429572116) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1053928081825906716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 102266795671606) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 139652607492186) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3244383) (lf 136354877866086) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 15033491552) (lf 828747003898052630) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 918828887084204072) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 112162400469046) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 123154362794008) (lf 111060741341206) (lf 1302667)) (node (lf 11879702699) (lf 1026915279751708696) (lf 1044936279626416164) (lf 11879702699)) (node (lf 14966972615) (lf 123151745466408) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696787118) (lf 1144016568389910586) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 100066162565254) (lf 11543085063) (lf 13960151120) (lf 100066162565254)) (node (lf 9076653868811560468630) (lf 1026937269984591896) (lf 8781695125257353756746) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 8043735273822407524396) (lf 8120868889) (lf 8120868889)) (node (lf 14093884496544365527102) (lf 8265123239698251857992) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1318945) (lf 954873081225707592) (lf 8781415867995595816972) (lf 1318945)) (node (lf 106115691323553) (lf 981870486713958428) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 1053954470104891444) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 136353669906516) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 909811795379175450) (lf 13221798021)) (node (lf 58827831877675) (lf 1144039659006836836) (lf 7305766419586253045782) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 125351036878888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608659657) (lf 1144014369366655030) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 864776894657298443) (lf 96767761055776) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 837769590141796376) (lf 7453376409769309945894) (lf 11215908654132681310224)) (node (lf 941365585509941392) (lf 1035953265466703912) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 900825484362317888) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 125351036878859) (lf 127556637229126) (lf 102815008776339)) (node (lf 105015911211163) (lf 1035947767908483096) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070923) (lf 119858310889516) (lf 14967070923) (lf 14967070923)) (node (lf 3350935) (lf 116561923440716) (lf 3350935) (lf 3350935))) (node (node (lf 106113677893777) (lf 13691347020) (lf 8781695091172493295628) (lf 106113677893777)) (node (lf 14161633475) (lf 8043618171436002656284) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 128649974693940) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 1053967664244621398) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1663115) (lf 3187075) (lf 104463000387596) (lf 1663115)) (node (lf 8633859947400709554314) (lf 85764591550488) (lf 7305676349792728727578) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 954865381221548072) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 9150620988537844842550) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013707411) (lf 10470121500) (lf 114360215797796) (lf 12013707411)) (node (lf 12550824099) (lf 1053944574500093976) (lf 891813893100847152) (lf 12550824099)) (node (lf 5704933445) (lf 1008900880973856812) (lf 5704933445) (lf 5704933445)) (node (lf 8523800679) (lf 1144019866924793920) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279039888305586188) (lf 1008906378532012043) (lf 7674512144379207122956) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 1144040757645852696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843357) (lf 136350985551916) (lf 1843357) (lf 1843357)) (node (lf 3162391) (lf 125358016593996) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 1144030862041055243) (lf 8559982885914686996500) (lf 12013838499)) (node (lf 125907840344261) (lf 8043735265026314502172) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 1144039658134208564) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 123159932829786) (lf 3522881) (lf 3522881)))) (node (node (node (lf 6346382602072256233604) (lf 85771235328024) (lf 108861583835156) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1144000075715018776) (lf 1044936279357980704) (lf 95119232770189)) (node (lf 5436465223) (lf 13422362664) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 7822338323837052616762) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670533) (lf 126453166161960) (lf 104465013653546) (lf 117108525670533)) (node (lf 101717107957927) (lf 981894675969933336) (lf 8781541996272953114686) (lf 101717107957927)) (node (lf 52232641372183) (lf 9371783753541599313964) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712122600) (lf 918844280918343752) (lf 16712122600) (lf 16712122600))) (node (node (lf 2080595991) (lf 1026922976333217803) (lf 6051252709085342334988) (lf 2080595991)) (node (lf 140200551866527) (lf 1116978477548240924) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 1053944574500094004) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 1117009263874195540) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 139646433148939) (lf 7453277320681902964756) (lf 55528894341157)) (node (lf 56630687948871) (lf 9371927859933582409756) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777123) (lf 864791189785149494) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 8634112177562782056544) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p32450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fbc03754798162007408d475d854a0b2a3a7c8450eb91cc604987310e9d51de0a781c4a7930a549e454758fce1fc643087f0a8e7017414f80b088a7017c2295471818e071aa37c3a103891ec604987b10229115e02f8456a8db331c664867d19a151a60c0805328d151ae04e80af059151a606b82f32801519e1258007026151963749340a8af515c1b05463813a0b2aa30c2ab0d3d1d663ac8092a8bf099c16442f5813202ac16442f185ea0bc49a053cb8e9e024a10ed3cb04394f1e9e38092a8bb02ac34f484d90ce213435e4c4786a2311aa2dc03b02015166197835ea8af0e4416553c78eaa1f4642287d08373024c9e381b8a8ab02ac165545381ae05fc02a832f05e604c4a1d876f8ec61dba9eac00901264f54399545190421e8aa27c0db28915136024811ca89702bc26154498092066c08d544783ba0a1aa22c0db27991fbe3ea87eea7df4fbc0495443806e09fca20c1dd04111d463a88092a87f030c16253dd83b64f72a1ec04903320462a1dc0d7022509161978244a873133c2b58536a86f15ac7fe53bf80964efaa1ac19528670a8c1c5543181565092a17c055048950463669410a85b0ad41cc542b86a20e52a14c8750f8f219c3e35427908a1e82a12c0990595508e06382caa8431e8c410874ca7ef030c14082c497cf0164061828127ed200640187da8e7f1cfc4004ba797ce2adc6d780f5174d2f9ea1080f301ee2f9aa10cb2301f229e2a0fc8210e7150761508224a8371beca0cc71310aa219c4324237846e505e3dc879990921e62a0ac0492827036c08e53bf85424efaa08c6d70df5503e43a881390ce204a5b1c42b097d2d065b18b410aee2cca42bc7630f3d200e42c88568eaf1d5c04947ab90ce200a3cdc6d305a60ba215cc79b0f560ae238ec6e10ae21c72a06c2d305cd4f1606093c4a7ff1b4c9ff53cd809206649e653ff85a64ffaa05c2472813024c9ea879ca80f217c3cd478f90a21e3aa02c19928070c1408fc049023d0afe1c882bea803010c04987b1022d4ffe173939f06691f1643987c4a7fb02b41c753fb8da60b9c9d786faa7c71e749f182ba8e9721843a553418d7a1c4c9a0884aa7f31d1c38e53b18d9a1d1c9d853f7806e01fa9f5c055008a07549f5824727eb1e349f9c8610f394fc602293eaa7df1d3c42f8748a7db02dc13882ba8e7f024c39f87588ea71d4c04947e990a21fa29f5c1d504394fa60b581c4a7cf0ebc27f8404a7cb2d745b3867d16c14f8e43087aca7c3017c24880b08ec721443b147b18ec621443a9473b8e761ec29e2c05902d64f123afc85f0ebd4f7e0fd8ce4a7bb0ab4025830304494f6e4228770a7b305fc089478b90be1e2a9ebc8610ed91f9642f87e4a7ab21843a853c7a78e1e020a4c05b02914f4e1c782a307514f4604c82c48f23036c08c47658eca21143c8475b90c21d6a109c05d04254f3e39d8792907b219c41e53cd860a04629e5c79301261cec3ab421385520982105c20b0022084a0a6c05b02994f260ea821a829b038c0a653c790be1d3a9e2c03500fd4f0e04c809b071d4f0602582ad277f076c11253bd8db634ea9ddc04d0762103a9dcc013004e0822438c6df10c71c6c3a3c8710e8e1f0e43187128713016c0a64387871202ac1c347458e8a1f0a9cfd39f0f894ede0f281e70d954ed632086fea76704bc0ac53b18dae4e829cad3950f894ebe42a87b590ce1ed23a0c8570e821f6c1ca47fb85660e52398c7310ff612b29d6c0af0b21208e389859f104621929d5c6ef06421c0a9d4c6e30e394e9e0d78396a74b1f5c3dfc8730f7d208e4338822a74706ac1cb53a18e121c723dbc7b7072e1d043ed539f90e61eca9cec2e926c71c4c9b187b6a737044417c484f909e1af2402c8591009204640888730ee91da637587288e871d0c3b453999032209c3e5539790e620429cac87310a54e4e1a2834705be097a9c8d38b0d954e3e3bc938d90b21eda9c5c023004a17229c4c1eb0556097a9c3c2a904b91316153825e897712ec04e84c4a70b1b8c1ab82f6a707003c01283f0a7030d141a4805d03ba0aa412f537f86d60d129bec0df02014d361dc934ca6f73db43148f64a6df4dbc8a6841f22754de60808023041d4dde15d878b0f57217c3d55375813202742c55373893e066c2c55371813a02b40e3536f884a107489f440b809a102a9b6c7eb26d721143b2460b8c02182c3655369814602a401453678d9e17649b2c713105a4d8e42c8868a6c3077c0f086caa6bf013424c840aa6bb1bac2c4535b809a1bfc3768412a6b306340e25211894602c28e8d1d109f24842382c1910b15073e37687048393073c04c81c8a6af1bac381535585964d4e05581caa6a3031c1d082caa69f0a94350534d80be1264227534b8322168c0e3446780be0ecc233458d8926013421383b1081916262c680ad0b11119e2338491089d4d26389839510ca219c3ec53478e1a10f433893458a6a4d0e3898811268321cc431533f8556098299ec1e304b9195e3868671087a195a99dc6cd0df6174c42a882b90ce20aa99cc275266f1c4c3d3884910d54cd6386843d0a754cce25984b901614cc64398870a65f03ac0a3532da6563e3c2828fb6a657142c28b8f7c89b3135c26c8028a653078c153822c9c171c342b584cf0a6938267058e090a4238ca705c50b0a1e382a993c219046d) (ReplayFast.packedGroup 6 0xca29e4d3970ada14d29e3c5e104154ed60359421048d4e1e1469386a7631c4c3ef8396876f0edc1da86caa7530bdc3df87b2a70f074c958d3e3048d033e067910e8f5b1d1c38c478d82aa0c72067c0cf22050af62b18106819f033c879828f0f1a07549c393f30f5a4ac4935924d22ee0e4c05a826b05794ac687981d50f1a033c9589128a70f091c9c3826b22ed033e0679102a713032425e424981b6046a067d0f30f1a033c1778249216e075414793870f3e1e843c787d1043644a411781d506be0ad415b906521ba21b40a7927901b6516a124d0f30f1a033c17790b703aa0a3c9c3879f0f424fcc3c793db0fa2086c8948055051e0114197818106be0d8c15b87150ea211ec84f82490a5a51a4a4453878496091c197826b23551e363c6910ea6f3041c2b181008f1b1e348815355806a05aca13478da1e6033c3c6912903aa0a3c17790c7216e0e4c197835f10df092c3e7d3f30f9d1e3689481d5051e0bbc437818d0f1a08bc86e90b7006e509c0b5941f01a642023c6c0c103aa0a3c9be878d27e6092c123832f04ce09a4928927b806e21ce041856500fd21be06081d5051e42dc84f832f0302035c12587830f3a1e7c3d0814f0ec61f4408b83630aee4d2c8a2431d81a61e0a18ac3150d860c722bac1890ae90476146811c90db0a5c93d486b80a24fba10ec0450439219e38493f88f070a5c3c1424580aa0912432c48727cd218638493b090bf00ec9bc4859818e4d52428c179290d213e14a93ea90931c3c9ff48478e124ea232dc70b0cb5196638586588cab1c2c32a46538e16194a29ec70d0a7914e638685388a6b1c3429a45d58d9e17522ebc6cf0bad04c602981308437011410d406f80a201ba123c055048d04ce0298132826f014c09b4403808e100a035c05100d510060238400880b011c202413580a604d210fc045043d045e0218116822b010c08a41138086044a21fc057087d01b6028806c80e3014403842eb8da60baa174c6d305d10bb636982ec89cb1b4427242e78da60b9a125c0550495110602b84408df71b3437d47198e121c62199c70f066514ee386853a8a6f1c3429b43398e1e0ce219bc70f066d0cd638783348e371c2438d471f8e121c7a2ecc6cf0bb1174636785d08ba71b3c2e9484590b2213a3cbc8590f2d20b642c882c904f219c432477790ce1dda39ac8510e691e2642887888fc3217c9e547df8fc21f7a3e6c7e10f991ef63f087bc8f531f843d4477f8fc21dfa412c8271049206641388189013209c40447f9904e1fe23bec8270ef9210642488409073212441c47f790921fda417c849105d1af643986bc907721cc41d483590e620d2410c821108d1e1642287848e67218439947e390c21f8a389c86f0e2521a6436871290cb2194389484b90d61c4a39ec8690e251af642586bc80131cf400447398e72002239bc73700111cd639a80088e671ccc004435f865e060414b835ea6fb01149e4535f81ae010c9ec411982ee046299ec04b28394cbe369940ca6531c34a1c471d8e121c72969c6ed27694aae02e9388898b017426251ff80ba4e1a8f5c03b26f9113e02f844e810f0164043408380b2020a112c04b0449114602f845088ab017c22a422d809608b2114c04b0451089e02582268457012c115426580ba099212ec05d04b9097e02e825e84c3017413047a380ba4cf2131c05d04c51036026840c82430124090408180b2020203fc05900fd021602c80848237012408d477380b64cba0a3c05b028d051602d81448297016c0a5440f809a103a208c04d082115e61dc935e8573012c99440cf819e44a208ec2b9048d033e2bc80cf023a499495592d32342014c0c0829b065e075412587a310421dcc9e3940123fd0476a1d90b721e6047488142918b760f0a08ec291009207548f5811ca5630a4486392b120c949e6840815520c91e460c680490f21033e2bc941324ca4aac969805303020cbc14d81d504961e8c4108773019e47fe93c8119282a47fa08cc05301a6054409840cf8092063408c800f019e507aa09d413220551662e280288f4f1ee442487a6a82715e4a2c90f3216e0124a4594132101522e14881d501a61e0ca33c151218d507e06080590f06053ca0f54598af250ee0c6811ea84f030402c941f810215740e354018092063408c53c780a6033c06d813102aa47fa958c0b704d6054c93d51eb819e036c3c191eb02a605448ae51eba30e05548f5527b80aa0cbc12587a310421d343c1800300d51e0e02a8181065e507c098476d80aa1e143c1884510c21e843b69466a4630c8c93d47d383020114179943a8af315e4894479d80a6509a2bcc79d21e515d62ba9401022e15e43b387d306c515d62bb8575278e0d8a3ced2b1216e0a6c029818122060cbc0ea824b0f3a21843e79459223a0e4419142498302014c09b824901ae48c2209c04d082552268a281910b2551a614d85790aee51a2a13c137283f1dc412542498536060402982b52206427c19780d7026e09243b8d4270ee14ac6179909e8fa720843e95237a5620bcc91b47f58ae234b23eac7d50fe91dae42f876a8f270024a0f8792a90f03440918112a90b0a24a41c0c30595520601283f6a8ff0634058547d813202742c95409a812092a99fc05d267d51ee3719340a8bb14cc9a04755815a5172049c7550125514e0229452a7df)) (q (ReplayFast.packedGroup 6 0x1e00382c4826b16e42f140fb83320a8c1cd8305070903660c7839f05460a540ea817f01ae1dc4196838505de4d7c3b082c527e6001e1338246800743cc14a81d500aa011401680d90186031c06590b72252431c832928122860cbc0a9876d0ee2092c00381b500064fcc3a48751094e01b206cc0d9216d034614a81d5008a214401980d10ec21d9c3ad93f3279e03ec12381f726f90366879829503aa0154022802d0ada1e349408791205a40bc89490c7065e1e0c436876d0496036413781b50f424fcc9ed87510f864f2409a479182a6431a3c6c29503aa0154022935922520cbc0c0878d10da514c125908104ce427c3cf87a127e61e443c787d10ea20bbc10f941d06c61a0c8a49439854a0b129b9c2a505914d66030829503aa053c8949279065e092c3cf87a10ec61f443e9941d26b2427a2b6d0f3052a075402a8045005a50e4a34928122524194863832f28a601643b6824b213e06d43d093f3009216549ed8751026a11ec296856d228a066c9b980b122720a942469148a87343cc14a81d500aa01140a7943928d24a048949065218e0cbc02c8151049642043cf93f3006a1d8c3a880810fa611ec84f80490162066c8a2848108ea450aa34d43921e60a540ea8055008a44a4832832f03020164125879f27e61d8c3a887d308f6427ca28c04928fd50e601682a522520cbca13c3470cd22b7a940c18102ee4a02a10c0ab0389507e06584bea83b0e441d0835f05de1e4491b540785460e7c165476b833a0e12003c32f052e1daca03941d000e092aa0ec32f030204c2a09c2d9069150361cd940185460b2a1b4c369016148460ce9210a7cf1a8434f93b58b7e19aa918c49f082548461589210a28f127c208411d8b7219aa016c02d2239044e24f840a805b00b488740cf8abe0732016c113019e43cc08e802d216d1e161698332805b440c3c29147024e00b28a3c1d5051e451c093940522cd1e160ea828f246200b4022828f03aa1e12016d065213e00b4a2290808f0b035c02980bb20ca09ac0a98785048d48c683291478176054c13593b4823b42dc08e91028f0f15741f841138226443a3c0c027041d1d36249840a836f1f641ca41b38852102a08cc6070825044e88180cf21e601140ea8113023208bc86e90b7006e04740d980c502e211d404041b3a10248c414690b72102054406980bb21ba00dc06280550f0a091c13384750105044e87981d5008a033c0db809b0132027405980c1023208bc11990dd216e450c8639147006e044c840817123d5044e0bb828d02a2034c3b8832d0f0e0a3402a8113048e0ad40d987810fc211fc2418481227245248a286070e4a1a82089c79f0e9a1d8c17783050226427a9f1c7c50f854d561d8840aa5630ec41f8484f804e0fca0dbd0f303aa0114146805500b2033c08c822f21ba42dc8a18037023a05dc05f884f0fc21d5c3c09451048e099c15a807f029e16740db4119823242da15fc2b10d41046608e90f3019e046404d8099013a03148a180bb02ee0754022828d00aa4ac43ab93cf28a21cec10d824b05de0cb415f8384a5631204241914522921c942c9927b8aa6164208cc0cf21e6047408c80bb2562500486e484f88f6120423f8483228a44e48a4819d009a4f9a3c2c1770f424fcc9ed87850ea204cc0da847b0a5a15b42ca91450ecb06742c5474d8f424fcc3c2875103661204241874c823305dc0ea828d02320264840815101a61dc419687650f0f048c42747658132026c05d81770eca0e141c8878703651e2e24091490e4a45123b2c2ef060a1d9484f47878132026c14687870f021cec15f878a8233046484092318246501484f4a8da4620e1208cc1d5051a0464123826915191d3e3a78736951b099c93d90dc823302ec0bb81d5008a0a3402a879f0f424fcc3c793db0f0a1d4410d82ef210205440698119036a04cc0d9832d0ada0e441c391450e4a19a4546474da28a45241c88725070d047687980cf023a4f8c8638233045e0754022828d00aa4d5486e911d228e419401d839d281a51148f580b70646091c84f814f05de1e7c9f9945102fe035c3b1878f0e9a1d4408b821f00d611ec27c85ed006244e489893f98762104a9aac28d281a091ca28874d26aa4fe2a06c26b20c94f8e86393e32239500e0e685a722851e2e0ea878b280e086c12582ef065a0e12a00c17128011dc609887710495500601b80810ac2042a108d36104214ffe1d8840ca7c703040c7839d039a157c0e243ab8d7a1eca08ed0f3075604749aac0b720c904760ea828d00aa4194135811c87570eac863523185621c9a1d5c0cf031e0eac9aa9081223a063c092884fa806427a08ec247023a1e7c1c8878f04360bbc191911c87570eac86380cf017e450c059911d031e0e742d381cc87ff124c20943aba1e60754146805527c60eac8c3826b048e04743cf83910f1e086c177923087570754022828d00aa4194135884f048e17b43cf94510ec61e3c3a6821b05de4fe43c8909f02fe035c08a875707fe11ec89c841307560ec439c803122614fe68329279210200b403553e3a7c6431a958c1d5051a09a495853e3a1e603049f1826704d2437401b816f00fd4fbe9b285d6a7d7008c1084765a6fa1d949af53e7856202c29f1c1d5051a4ac29ecd3970a694f2e0cc811ea3d7217c8f581010bba038436583070dfa) (ReplayFast.packedGroup 6 0x4e72a57c56f0a6d258e08e8962a95b275428b8a1ca2f3055c0a89178a957217437d54a9854e078c11354a785425282438c7090ce619f443854a58ce608fc3e187c50665528e0f481eb0d9552860ed8226a8eb02642604441890a0ebc20294750881527e06584c0a93b035c3d8549b8dbe1c6aa4cc1910161525e2508410a92b0a7c1645493853e09ec0ee825c86631c3c198884ca92316bc2eb548fa8fe02c402d8348a2b3117422d9158a81f503c29b548d86461c0aa45c03b020d52261518384a90f132c9a3547f80ba0aa40585477855a0892a37c5a302de072aa34c0e907111ec602187b08edf05fc098876f0229519e01f85e1041d517e0e9826d285d51662e094578dea1b2aa2ac2c300ee0a1a201c48d0bde100aa27c19301c604829b6c49926d9509e32a82cd869a08f41a140838186020a163c2cd01360b1aa0ed38d0fb505b60b683a4a81b0d9416c8342a81337aca03cc410c6e376aa01c5ad0ba54fde41a8828820b042c0078104a7d30aa41c653cf8da2212a9e4c4a30d414df606284c0a6db0ee4206535f905a20fa1fcc6d310950fbe1f7801307f14d660628082a5cf00e423783b307e14a0637f86bf0bc949e616887bd05cd49b640488688ee319bc3b8453d8aee14f291bc351066d488e168835705f1488642588410cb10ed636285e50bc600fc1da83f08f931f249c6879aa29309541a4511d8b721992881c77d10d1431e1f185e2a05f15bc29c502d8fc61ff2437c5bd0b7600a2436c0f902b9215e1a683968fa71f143ba47a184aa199a3cec7c305a61f1419c479184aa0d0a3c7c2d306711e0e0ee825e8ee3015c02a875e8ecf014c02887638356056a3afc5af0cb11856265853a8c23016406080b08adb003c1044363807202021afc32f06c50c7601d820e830b06140bf831c830b0614910818724d906160c281810312488a18ec18303024902125c04309fe21949b68116843f1d7c3a4416b8b7e199207dd1bb0bee46c2067c2a5092e1a72059c19301c60512046c54b0ee5022e2df869e8007000c881402d815e12fa001d0b7011a087c8798003005a02cc067911d01160a540ea90c7035a03ec84f944501b644a4197824b0f421f441af836105de1c5409080ab015a066c8a2871727ce452207dc31d01b244a2067c29503aa03ea059c08d043e1844863408da23a42dc01683a1043e02cc067808d043e022c05990f3005a0e8484f856d01ae0754894816b0f060644a3b408d843e0234308c0bd228505ae14a81d52252451419782f304961e743cf87a10ec61f4408b857706c5023610f90f3000600b430890c7223a022c059829503aa0e8484f914301ae02e483293c502d602341339129048e4d2c179879f228a1d8c27b81168c23215c84045758332046a240c5c728b111ee296858a831b184430a86ca819f0634067421fa1e60a540ea8003005a15d485b90c701f6447485b84810196087ca069128843f1204065829502ee0754022832f0ee20c74125909f0f3e1e8406d878f0fa2087c23d906502a6517c436447b83aa0a5406d821f009211ec06580590162066c8a2848f22924f9c38a9456843f02ac152812122920bbc10f868306c5120688e9143090244a4a228127213d12060bb81d5008a1dc42409145063a513c84f431d83aa0a54197824b0f421f4406b82f30f0606941af40fba18e05dc8408791024603ec18e4575a1e60a540ea8003005a031c3e98767216e21bc817829503aa011402a8175031e06340c89129213e451419780d705e615d43ce4767818e0a540ea90b721021d9c0a7831d073e063c0e685a5228a04940c180fa8ecf4474063876710ad1f4e01680c721e60a540ea8045205a42dc8a187d310de40be0b681c490df0e7c894832f10de5072816c02d21e6000c88e90b70742450c06381d5008a42043e981c5029e0c74a028857824a427a3e9c175031e064489487d322890ef6a2a81c487770ef41dd86ca8fa712043b8c055052e0cbca0440038006440a2b6c2a30f1506d691b92e681b30a8c1cd878a81a30edc1f8400789261032001d0b7000602cc879802d0fa6001c0689065016a431c88e9445036a427a068c007223a0a8c059839b011a431c05e878b228502360c793e8800f02cc003927920ca02d486380d90ad9001e0599081280e1e4488e80b3011a022ca0390c701a607543b8832d05460e6ca0293f7213e437406882ef070a06748a280070ec613dc08a4007811a02cc3cf800690a3211440a85348fa7214442b90f30006023401690c7017a450c0ea9129065e092c3d087d10fa6036c816835f07221e2c1529426a05b0bbca26485190ae00b48798003011a02cc428911d011a02cc1d090650fa602e40c6940290a305ac4284857a1e60754001808d016600b442b831da2520c7484048578f22053c428d11d0ece1f4e0ea9129213e0cbc3e9885704951e46a3390808f1b132c29a40038006440a3c5c0cb05951db60118100819f033c3b3c18d28dd1d860cd8120894f4e941ca4003a1e600b400184a7216d1d6e3488726894f0a540ea84a70132030c06380cb20ca431c8a1815302ee1d6c07dd09f223a511407d9081065a034c3b8475b82ee0a8c14a81d500aa011406b8771065a1d6c1c2838b05de4d7c9b5809309061e2a3adc39b223915b684f94052239129ea06911c836b0e6c0c7947701b1))) (q (q (ReplayFast.packedGroup 6 0x245c1ad82d70e1e278c4f789eb0a5e1b9c2d686cf2681220e37589e313d215bc500435982560d64441855926ae2212441c359025625aca6080a3013e15642c58883115922164428a050ae22852442c56b0aee28ba441c1112471209609792688cdb0284299c01f04490836380801d001a007c321820d0206221c44a91f286b304ac050809f012a071c1ac42778146027c02f805b0d821bac2c8855080c725aca60812b1246018c336827711be22d436680a100b2017400f805b025e09be16b870f24b245c490f826f0e261f3419a82f3044a494a1acc2c9075109de095892300c619b402f805d1126154c2ae8359047e09dc4678885118509de16b86cd047e19cc38794a50e2640f41a687a904ee228a1acc92300c604ac33688930aba154c16b86dd0d9a1c3c1ac805f00ba209446388cf11b6132c33585ab26810d6616b870f00b2016c29989bb11160d62299c6dd0d9a028402f805900ba007c02d866b0b5616fc1168003110619e4034934122e214cc5074883910626b49a084cb1365224e16b86dd0d9a1c3c02f805d11a627344798557140a132c0978893143a04743358a190b5619dc9a0489385ae19cc44948f38256234c4db8069139a017c02c8021001a017402d919322e208fc479811d14320fdc1e891a2910b10f496b466d8abe288a031c063110a19b246ac43d1c15209602f805d104922162b1852510fd2096339867711b6047446a466d8b2a145c442435b8cf2220a031c9230d9a1c3c28b806312c6254c3e18555272e2574097932912b1018e28b80630a16271a031d4c10256248c28b86cd0e1e018c33b87130f9a0b5c2aa835b066a04bc28589e286b715541ad812f141d0d6e2aa8a0f06ba0d342aa94c10256248c28b835b0d9a1c3c03186770f864e5c2ca80a3013e017c02e93291402162c39586bf0cd5167e350866c86b71b3438780630cee1f0c9cb82d7029e16541ad85550b3e282c445932913e5167e38786770f8620ec16b80a3013e08fc2d794a5207a19541a6812f0cf652f42c5872c86b71c3c33b87130f52275411f94a5207a0d3409789cb0aae26b413bc3a300d20acc13b40638d9a1c3c02f8059009e017402d894110d22094292850b00c627cc08e89ea86b301a48b8406385ae08fca5292592456464c96b835b06b2018c0a9949d08fa121c2cf494180be017433c8673110628e408e856113a924f633d871a9273071c0d39248926b016402e82869257174c494c82f0f71246616880f305d1245616882e88eaf20843ab48fda3c6054c8aa48f9a2c245b4179917291e7222c2aa8553295923962a981c691734d8c99748b58aaa283a451c8c3025e26ca44ec8550f6a4cba44ac89503ee07fc47e489591ca07e44a04893847e40f2446c5af0ba5222ea5a88da910b225429289cc9107017c02e86730cee26e2095d4c10142007c11288b5057a07044458947057a0e740e083a10ac604aa3a1c43d0ca504ae15e819f00b20074006805d003e041c2b28559050e082409588f91396227448c80f703ee47148f782f323e904ae095888d12ea14644be412b85a2220c3dd88930e86228c4e680f70255220e3cd82e7117203dc44181f7110922e647981f71229224e38686d30f7a22e444980f7135a24a448a48938f7a1c344498885125319e438948bd887a14d245cc7bb1012017c02c88b9110622544498885099607dc27291f908be455245cc7b30f7e017402d894b0a32271a445c88b12c2158c28c8952916b028400f82252982454c45a88b9117a222c0798928917b1554495888d113a04bc45e805900b642b482982f302ae42cc1ce90a892571554079892b127a04bc45e8111127122f602d908a917321fc2ad88cb0a1a234a45ac01d001a0404a60805d00b624d445c88bd10fe22d416b82e90f661efc465894b85ae470a49ad1530aaa007400681010142007c11294c1126a252ca63888c929724d400e800d020253044a58979022241b24a5c93522a6007400681010aaa532249ad153003a003408094c100b2017402d894b111624a449a82d305d21eec3be81270aaa0564097895ca2a7221c8e0888b12a6141c4ac4935a392454c1ce91ca910f4e6c49a888701f2225249ac0f501e624d29cdc87f116a03dc46351c1a382007400681012982017402d889512ea24d416b82e90f661efc4e391c38dd204448e482f8a383007400681012982470443f906d0222232a8e0c01d001a0404050801f044a53048e0888d12560b4417487bb0e86470c0cf839d025704ac83d82f320e9470e02c805b22a604444bc51c1803a003408080a1003e0894a6094c52735454e8e0915302a6470aa64d4c10142007c112939ba98e0b5c02e805b29920ba43d9939b2392044417989e3025e475a8e4d1c9065e4702a64c05b127a24e4097811123814e6e16b87bf0f8a0cd409789e30dd24e6aa63c2d700b6221c44e82e9025e1ecc8e091d70f8a0bcc19a54c58aa65314451850713d1531628094c38a322262405c7bd10150af602c801d001a016c15e8172a983027c00e8120a7c717fc365503d8e1e017402d8339207a4f8aa5fc84b105e1742a5eca1506ba2572a5dc2872973028404a82caa96f003400f820e937326ec08e89b8a96b04bc50554b38e1e209aa55ca4d0ce6248aa52c70f2949259e3de94aa92c7017c02e86730cee258c4b354b185a6) (ReplayFast.packedGroup 6 0xbfc11450a983b608a2850c6c70c4141f62dc85e4a0cf127415586610d39415601d8108a0a70f44a48503da07a405433a8f66a07b19c43378f5ea05b29b4534851b14f92e365c6909697472d5c58b83d116492e3609390c096d3032c06385a891bf03ac46f4ab383a20a6c10d4a5d8b8600a21c7c349071d1036303840c898b078c262492388e212ea472c0eb0a9e0e223ffc49b0a9a163a3f1c0e327991a6e34d87e3170207ec5c647e383ee07e45d1469b96d22dec0ff8b6a8d33058c472814689571a64057869a88ff095414143d58d7e1b149db82a1044d0eb62108461006202e423f83ad14ba248c3f387e90fc61ffc1ea8519095529762108461006202e4283850d07aa40b42554a1d8a0e14342898f90913f19d42e845a585a24d02054c5a5113e012420a841d08324284054909a935b105c8a5494783a2251a3d8c54d028d05e60bc80bb0f61227e4d685a48f0f1b04364831e815302a404b8471097d169650e85a5009a012484e8125112d16960268415113e169489d8421225e006c005855b0f0d169644f804d0092427450e85a5218a048c45445a5809a012484e85a509ee44f2529c5b70bc51cfe83a85f7211112be39f84ae945f1ef41764a23a236106488c4a1d882a006c005889f0aba157c2ad83f1002e002c084804d20fe106483e489f882a227a50cc6fb275e0ba250ac29528bd283e49485d894170a549f84a0588324432500c385224d251e117894693e71bac37f49ed92ce24524f4d14308be419a4f2c6af05d107662af814683af07640eb86bc93c716bc33785d2843b16dc2f241b1836208724bac97521f1276e325864913ab16dc2f449d18b5a1742311c7b505d9187e31186bf0c3d27364e6924b02aa46124e6c15702a245d24e5c7b505cd271e0fd932e937726e4838904f02a641ba4dcc9b920aa055485449b982ae054482948ef8f6e1e6a444c6eb0e01043e44488ee821b043c08693d4936f1bbc1908700936724a417349a5a0e604948474955a12a049483b48a580960124848804b024a41d244fc89f114a279429189a0914b143428889a4913f227c4488509112d22264e88219129d220644088a5111123d64f68955043223d24d6c4f913e926a685081232105261e4c392cf258617bc9684987930e4c5c2f89318930f17cc2fb932481171884045862292fb0d5c423839512f31f7c43d4975845e444a452c2191149258e85e8233217d25860538097059525761b583a692b315642c549538b6e18824a5c5f72219251e147821c9283099449cc2d90689249e0c9811a92470eb420c8400923b004c00d8021004e1364277440d8942103248dc0ad013a0732237c46f122f0ecc22748f38de61ca246fc54b0711236e9db822491a714c409b411782fe035c08b475787821b2a343c7570d0d232e24e865d07821142463c6db118e154c7d648c78db21b6c7e386dd1c761ab436688d3069a0dec74e88c70ad21c9446585bf0d5e1ab40b58667087608f429a93990665231e36a87270cf61a2c7e688c70d521aac21e86711096210432948d38db61ab436a86d91f8e1b3439587290ad21a2c46548cf9082205a465cfcd268e231e2ae8f4a9187046c18f48b99172230c53a80f717c5230e07980f9163d22e65598ba301ea36aa45ad1f709f24712451c04928f122660258227003e02c244ac53702b720440ad48938de21c9a1ffc43507fe10e2445c6ef0c8e1bfa443c6b905d522162d785d091071bcc1b8872a84df16dc137487f8b72093c33348258ade14d22cfc07d050d14be1ec83e700510d6e007948086b30d5c1cb42778072021a0dac05f00ba4ed2031c063130e06d400142378da622e20dac96b120e291410c805900ba0a1c1448947056607bc11b932e80c7018c313812b120e2914318870714b1018e4c3812b2982028404f80630dda1bc41c780a1003e0894051805f00ba29644b5890714ba06d431b835d14724b5408e8a4d0d3e194497640638c4e04ac3808a59120e18ec31b89a9147216dc2f183e313b614144fc4003930e04ac4b5800300c609dc381852f123a193405180a1013e1bb4375891b0d460e3c493867d06ba4bb213bc12b0abe530413b88cb0b3e236c11f805d10fe044491542778256028c04f805b04ee14b409787030dd614bc2c9926906b208fc4f9857714a50d6602e805b24b109de095827706b208fc1ad859f8e0614be05180a100be017435f86ed0dd6167a1adc55314150d66050809f00ba4b549ab838e84ef154c9ab94bc80c7018c52c426f8c7e178a106c6e70b624d02001c06314b20d64001856313d2530c4e3400380060d64095820d0aaa09bc465420d86b2232c001835902560834137c0a3013e016c4f1858b1049083609580590042003413b8917138e08344d18557135e01a41e583f12345000e1ac812b0146025402c8021001a000c2aa82770ab2245c4f488cb138e155c10683f1097a26bc4d18069079612a48d7400386b204ac137835b13c619b402f805b00ba000c298809f012a016c4f488cb127222621adc9e3122e017402d823f119604bc92c426f825619b44b594c10ac60d6ca55826f141e248c16b805f00ba08fc96b823f0a6240f2137c0a100be016402e801f00b624744ea8a0b00061b44298826e86b7159409583590cda25ac02f805d00b6193408e86690cd6000c44187010bfe)) (q (ReplayFast.packedGroup 6 0x56f2af1c5771f6d578636995d69fe71c243868ff2abbf0b641bd8344abbb08f4aedc2d906f60d0aaecc1f725ad575e41387d9073156f61a28343027204ecade55d5ab8e0572ae9c1ff26cd4706a068365238155de7b386791ab148a6088820b2451419e8339576aba3405433b8d5893974cec42a86b91395573e35789b2ab9b2064ae5c67510d157260d38158ab8f1b4c3bc877f271a1c4cae2c6b505d1570e4949402ab7719dcadd55218ade5482612c1ff03f63092a79c0f3034a53caae0d38d110d56fe2b7957eab7b131446155bb83fe5682adac6e32b6956e60ff81fb185556de2bb856f1f7156d61ab8866ab670d241a282a904bd56c636b86db1f5d56be36c86db1f9556b611e9220a6070d341a348018356200220fc4250846107c98155ab8d8e0d0aad4c03d07e5569e0778914ab4b07dc65b55a385b20ddc1a155a18da63d72acfc3572691567616c86ef0d95531ea63825eab371b4c4135599899e34723a0c7410df5565e7058f7eab2b0b641a5559390d220647058f80ab23133c7bf558f9c163692ac6c82f22e9562e33b8826ab13157c0a38348ab0f07fc0fd8c1c90434d9444247ed90421fb2a63c5bd298d55f63de957cab0b089431055838da24d0aac0c82d0fb555fe33e86df0e313ec62bb8fb0aafb1abc173557b81ea2af2abcc069234d324e0fb8c92aaef0dac8f9557585b250341b286ef0642131418b557383f630b2ab8c5710e3155be0fb8c94906b20d4429556d85a21b9c35e556b869a1feaab4c92905d9559e3ef942caacb153c3654a6981ee29a28e0c4c52381558e030815eaac304b40ac555f83560694558555d8dd61c9aaadc7270cf6194aa9fc6d92a7d555e3858d0b2aae3492aacc037010d555e3389552a8f70b44a3d555583fe4b5e16882e6a0a70f4433886d110d21cf496b87f9105a119413690528eaf0efc3ab4a2f945e1c4aaa9c84b1082554aaa8c66f2aa1554e2d8867d0ca549e6339867119b13d7693c87129a9f0b641b283449a2b353c33b86751a29353e6a786791eb9554633986711a25553e01b8080aa9b06ac9d8554986ae4ec2418c83110661ef4404954905d553ce1ab94f2aa970f4407c88690d660ba440495498d7613927b0c6710cde3d82aa3c0c5010155160f782e6aa8707eca0155418d864dfaa9fc6290df51ace3dd87bd10121c4c35984e4aa7b0dec379872aa62f4c5c27254db8ce2536aa9dc3b9093211428f9d1f30e55389671283571f1954e616c8379068554de1a49535868606540a355338e1616bc3379531a6ca174aa97c07b050d54b60d581a5168d54ae2858faaaa5315dc29a55278dc215dc4334aef95de2f22a92c0ad0719548e35693a094f306ac53c4457804a115aa90c5711f4d547e36686cf1bb9276e4ed85eaaa3b0a7c132551b8046009413280af08ad540e05580ad2a0554660ca838aaa2f00940098106aa2b1324422551385a20baa3afc66f0ebd544637183570e3553c638585b10db22134a7853af81f24ebaa87c6f10b6e18929cfd39f0f0952c638786d329614e561a89411272a1e12a86c80910614ebe3cd93af2821492624e82ab2a051a9e92486a50d4e1964a85c8cf0a7549263e19221272e4922a84d3430c29541e3788624aa0b0f041d985e2aa07099401384569f6b14147da55018a363c9aa7fc2d107562452a7ec3df04dd53ee2828dc0a9f30c64a7bc19301c6051aa7ac0c9098553ce3db8914a0cf0dac833549d8e125272a78c8550df52796413873d10aa4e344f286faa9df1adc91054ed9c163f52a73c63d0b6e539a529c63d14a549b693684e4a9d70b3c1a254e99f3a14047e854e78dda186aa72c7b305cd538e33e8f2ea9c319f47ca4f738ade15c47b954df81f203dc53f539b8a324e6aa6ec67d1bc1536e2d89220a9b3188c42a54d789962092398c0f90e6153562bb8fb28e6306ac48a941d073102fe05f873090030e6440086faa9a74e3440a54d18026083aa67c18b074d5336161828aa99702ac0e654c98f1e4e7c997465b8b6219f432d4e9d86a23a72a63c1dd0bd1531636d8dc4814f029c01454c387be17a278bc5150a023c5a1f5c3eb297b081c2f454b5982a03e47cf54ad8d9a1b446d954ab831602c2a52d38d1229527641388552821524607b80f914e552062808fcea4431c2c9105479853e0b2a577c1a715dd51be36792d6a8bf06ac0ac4a63835e298a833c72d0e561bc483353f18dd61caa9e6c1ab1df14ed628a85170a023c6a9cdc5150a022bf296bc70b0cde4b5a98bc6bb05d11e76387879ca5af16bc9104d738dae1b746b94d7f8e1e1c2c6bf52d189920832125cddb0cde37920c3c18704950d7e14b835ea0a719bc829469983161a62469c18311a54b3e0c8946e8edf035c3b7453d899e14f2122c297048921960238864a227079488947ff832e1ffa3d8c1970f614aae1529350a4b319bca48492781c6249a929c357108d237e0cb88de87ab180c1ea408d832e0232925c65f25551e8e15387a2a4931adc29d522b80a601543c7521f8946443e15580b0a1bb4374117910ea3f30cfc1d351f78e121c3450951f38d860d0a8e5d3970a75472631e86fea387076c11251c185b20c5a8d7c6e10e31468e1b58728a30b0dc447951758c5a07e433b9402a2c30a8411551558c5a07e433b91538472500c4158794a287008c007820ea227) (q (ReplayFast.packedGroup 6 0x21d45138a2a944b58ec0198563144928ae73192531de9289e2b78fee944b0b64ad9959d1223008c01384da8edf3fcc4348819204e3d547f7473580661cd43b787f98b6a04f4af3476f8e6a15946a386d3200e1c2c38987a90f7a1dba3cfc37b2b791dbe7758d49197607dc15a92d704ea57747274735a01a159480385590ac61cd47c7474f85b21bbcad980271efd1cd63698fdf1eae132caf193468e3f294c1ec84da8b6b0dac9c943f18e121c2c8144257904e21d438f40fd84ae0d22019c5590065034e3858826806700cc0698dcf0ac6369c2828db681a7158c01980d31b6615946d18dd7295a132c6f3962f268d034e2b280330ac652b40698dcb0ac603f428b8ce31b2e10f443488192b1d07f62b4955a81fb158c28b8dae81a7158c6d485051b7100ce2b280331fea3fc46ad86d310d21fe440c80fd099616d439a80d303fa0fc421e93470b2e118c2718e6489eb0b449ce43f18da6356c39e938d1a32388416895ed191507f6aef812d2c19034e39a85631fe203f42da84cb0da6356c39e938d10d220640a7832d1eb2289c5128d4b07e24d1c09695df1ca24b5c16881fd03e64e747dc84f501a51cd607e85b509961b4c39a85011fe2356c43488191e9a10f4a6b8fd68e6b3d6480795b7268d16d6a40900881fb158c7f886d31ab621a440c8f911f363d0421e9596806700cc07e45b383a61cd43cf942e81fb03f428b85b284bf077412f45b38ac63e2a07ec5631f0614147d240338aca03f428b803289a716dc2f340338066401c6a384cb0e1a1b4c43488191eae4cd409695df0a0a581c69786d30e1a1414434881909964cd4029873d271a1f0c3df814f065a147c3b78e3305a24d04173939d05f616d40fe804501a5075e2b4872a80673ed46a3870d09a616cc369870d10d22064265933500a61cf49c687c30f7e053c196851f0a0a1dbc0eb8a2b1ca60b4436e82fb05ce00cc9ce41d78da61c344348819266a014c39e938d0f861efc0a7832d0dae38cc16882fb05ce4e74022803383ae00cc06945b38da6351c39e938d1a2257bc70b44d385b21c343698d4710d220647da84cb09a610f499a812d069208f491086ab0da61cf440186fb0c4e4e02269c5051e851346438867d0b62509a07ec70d0ac6053c7f096230b6638a47178d27087a1494369870d0e7a4e341968f9d1226244467782d10dba4b5c9ce803324f21adc26884d3244203f40e9874ea4f31b4c386873d271a4b5c01982d110d220642d285b501a53e76369870d0e7a200c9c6886910321fe47ce82d10dba0b9c37d81ef298e189c1e285ea9f3b10f4369870d10d220647058e229a4f3f846934e2fac46158c7f0870d0da6577caed812d047a21a440c9329295e3dea714c5b32c46158c7f0870d0da63e74714843d24f234ac71782d10e7a4e3417381f7193538a63868d278da6349c71482d10e7a4e34ab782e69f3b16ccb1185631fc21c343698f9d087a564c93cc6d326053e7616c870d0da63e7436b856f10d2219c40c834d068a04b49948f7a8b67158c79f40d38e1a4d1c4229335030616cc0699278ac47158c7c75501853e0e9aa77c5352c4614eaa63c43d08c611942cb826d29de14d293cc13127b61cda7f0cfe10cf219c46934fe19e7a19cc6854d9fa6863f82671d2791b3e338a7f0c4cb0a6d0fc67ac95011fc24cd48044257ab660044013825707e2531ab20c4cb266958fe008802707e158f60f785ea9fbb1c343858fdca95f10f43535381ac764e042f254578b6e515a7f9c70b1fe53d5626594ae9a8f351c33886731a21351e7aa86791a8d3e26386870b1f1158ee36385bd2b6557ee15a8394aa033f842658f90912302a444853b58046041a7bfc02309b657ea784d6190685287678493b52c3e2c9c50e8f7e9e133c24a80963a9e133dd47c8850f1e1158ee79485031f7158e62b8856f1f5958de2858d90abcf1bac1b596010ed2128c2c5809f2bcd58d6229963389361274aae4ab79b7e143455b5623825a588a6e5c70d0e16372ab18c6dd0db635a2b17c56b1b8558b6b168dd10ad63712b16c5710ade36dab15cdc11b42373446a8de4ac533754292850b1559589e620863b1b29367e33c8d9eac4b0d141a3805d2c31588e2b495409ccb3fc43698e652739588602d805d068d587e292850b0a422bf2732c6bb05a23992b0ece391c2a10f47184b019602144c2938f1296032c042878b2c934f02a44d3561b8e1a3fbab0cc2df05c200a2b0bc5bd03d94e4e1a3834500ba1b0c9c9539d8da64e72aa0d5412c0158561b583a4ac271c343e19397265214ec763843d1db558469948acaac1f142c2928b34ac1b4cd49948f4c9fe31c343858ff09ccb391c71e8e211cca582e2b5934684bf0a7c12f55e7832e579a9c9c36b27260d1cb04c2ab0e51581e36d86dd1c655816057858aac070d0c92586caac030dac39555ff8f864e5c99a55fd887a4c0aafdc2df0b7a1b2aafcc1ef2a2555deabb86710ce6345aafbc5b10cfa509ca4d55f5a04a19cc6af4d5b9ab619c43398d189ab7356c33c8f68abe70b3c17355f18d821bfa461c36505b2230aaf7c2d1190a57b60fb82e6a35f15dc8d755eb8c421874af4c4a10815579e055819d272557961a695bca6071c2c3e19397109621042b7902f104a04b435b86ad0cb2219c11e9302a9db53b47fb5529899e54a2adec6ef05b2) (ReplayFast.packedGroup 6 0x494c72b871c91ab34547a28d9d0dc21b4c433834d06ae56f470c47a99ec6405c7e18ddf099e15ac36993468e6b3f9c7d395210dc237243698867069a0d5cade8e408ae700cc2b287f90ab21cd43678d151fe62cac56585730ade57f441387130f8621d43d4939724a623546df8e3905b23b8411e8ca51a6a07fc68248d58d9e209c43a871d069a56f473145738d9e3fcc3e193970ae6357446a8d3a8ae71b3c7f987c3272e1c4c3de87a90ae637a47e881ff26524b5c0968e6705b20d24666823d1a0b0ad413a4acb9a2a2cac565856f0d9e3fcc68a882710ea494c68247f58f864e5c41388750dc21c7499487f528b934167a58ed51c3d2cae3678ff31a962cac6c495fd1a09362636795fd104e1c4c3e18d891db621d43de939703fe1c74994834d025a57cc1a24b2b8ade1b3c7668ec70b5e1b8426788672c264d043fac34d025a53aa39ac0330aca1fe42ac8ff31dc63fdc3678d15104e21d43ec87352b6a1fd4ade834d0e3a4e9c5954ee5887a414a565cf4f0a1a2c623facacb0a1a38c239ac5711c861fd439a8c9c9dc315bc1a18349069a04b44338ed98d5a14da76ad5e50e393b4609482ec9a973b4476f8ee51a963bda765c0f7145d3b06ae886730cde354272bc34d2b7a395a732c6e10dc638d23fac56f0fe9390e2b78571165522360fd888c90431c2c4104e2f83f22a0a446d2d712522232714c9b311193896386870b1fdd387610c91549c3750741744e13843217ea6ebc76909464fc26e2c49b0b1536be46786529ab70b9c313892a90af15a442b93f088c710f42314d5981ee13d23fcc7f90f3e351a6a5c4cf2c153456aa88d149a8f1baca464d2dab660d240118d2c9a7f0eec2094d2d804e136ca514d2b8d9e54ca693d50d0bb1347ea6982e89a2300d40834abd9b8a143455e4ce3855e236a591c5e3007e0822019c5590065289e32189f2806715942b180331baa289c6d84a2b8cf615a4aae4a278da2372cabb87c3272e58aa438c0e728991dbe37887288e6b06bcab387128d03126c2294515a72e14da106c5030a3a2cb2019c559006503f600893b4806700cc07e95e70ac600cc07e85650a2a1cd4340957703e63fcc4db8fef0dfe1b54a74820d05a2398a340cff30d02158c01980fd0a2a26dc39a86d30ce21f0c38993970f7a1dbc438843d1c16535c69d8cab2bb238fa438c5010e9f38c469695d919391a062b1803301fa145439a95e70d011c7e386870b1ea11a062b289b71fe61a047b58f3d1c3a3d4437182d12aee083626586d326821f0c2d59397041a3d52340c5652aee3fcc36987c326621a0437686fe8a2b00cc07e87350ab2158c2b286430c7a579cabb86d31fe6209c43a871f0e9e1b4c3b785151e4257f479a476f9f4257f47c5474f9e2e3e6238fcf670d033dbc7a995bf1ec903f62ac80fc8cff140478c41b19efa142478640fd806603f42b2879f0e6a158c0d888890f3e0c8a0f9cf7b0a1a2c8a0d8c6430c7a55dc36981b10e161c4c3de81f31c8a34fc1688a2a83e707cc76b85151d8107ce369870b0e261ef40f986810cfe34a428a8d088d033e5428a8f2e8cff10f4369870b0f8620ec43488190e261ef42d894db0ca619ecaae87690ad20d3429a93490d7609a417341f39a2e387caec8c888363586cabb86d30e261ef46ac8cc92bb2398a07ec5591fe603f439a86d30ac61dbc0f985ed0b6e1c7c2b295770e261ef40d8867f1c92350496b81f7196919fe2f685b703621b4c7f9957710d220647b78573887a53b20d8cff32aee15cc369882710ea1f643e08e451a7e283477182d1036256822b9c6d32aee21a440c882710ea338c106c12d144d07ce3b78ff30e6a1b4c01985630aca15cc0f98fa11fee55dc26590210da608341688e6a841b083473541f38da615cc7f995770ac61f0c41d882710ea19fc7f486df0cfa16c438d8655069a08f41a3812d03e519fe981856f087a55fc76592531c3515ce7f995770ac61f0c41d88691032209c43a82d90e9e04b42b98ff72bee3fa22b9c573260615bc7aa843d2afe3cea2b9d3291e9e59047c041f38da621a440c882710ea338c43881f305a215cc77092d11db115ce1ab95110e3a19f47d441f39c8638c42b8957e83635444929938506b207dc0f986810cfe15cc0d848719a3e3e1c76a8e2510e1338e9818f550ade10f476292531c25289e36987130f7a4e042f28a25859e551238fc0330b6e158cace85650e9e04ec38f85b72b3a158c1da491f898a1346181834281fb156401985652aee289c385863d0c861cd43698563029e0cb438987bd144a03f41678ce300a613446b095ed19a1134638586d32aee209c43a84d10da61c2c38987bd273a344468b8cf71a7e247c37184cb24f1344617386d3145607dc265856f268e3222671c70b0da655dc434881919c634447d04ce38da61c2c43488190e261ef441388750c7a13446718f55145757b465844d1a9c23b5ca888e2a81fb134409680fc944b158c2b28a27006618f439a86d305b213440968a2489a31c2cabb8869103213445158d119ede59047fb4a2b945634aa268c70b10d2206468884d119c5344651595571a1610f468f4cef86924fa41a24ce39eaa34fa268c70b0f8620ec434881909a23d547f44a2b9f421c2c3e1883b09a23e52513c5590edf1594abb87350da6158c7f988271f321dbc0968a25204e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4e9d9938f0f354e0639482ab1a760d1c0748146a6830dd41b980b09c37386c7c65303a04a19c47b652d185160a241608264a53315bc4235279a81a0d9413d83a6a4b301d4a6652299fc60b22911c2d306a21eda910c5bb07ba178a053c0a1014d435636386bf0631185e30b86ca957f0d4455f50538b7a08142f250298136532a804c18f02e5400e014813b2c4933be0c78cee861b0c343654275847e09d27f4c2d31fd13ad6387870b1d693a9e386870f1d4d3fc638b92989fdf016c02e83489ee70d447b94fe986a20cd2162c09501420b127f1c29f054a199a7f0c03f0bc53f3e05593d09f7f06541c4456d804615b27dac2a904c93e9e1df844e8aeb0c6c2ba83168f6f1edc17343c38d921b1c1e14fa58da652b27cec2ad044d3e6e15886a28dc71b8c9114f8d86a20e5a7b9d5fb283a4cba6f8c6f51eea1b2a63cc3511be131ae62d8c6b069e31e2623cf73188e31227aacf5521a92c06b0f8b009f0f07dc9974f8581ce1b2a7c1c09b01320e2a7bac2db1ee93dfe36694f09eab3d548834f7585ba00a225ec49509793dce1ab835d18b93dae15782269c873dcc721433786a24e84a1483369eab08bc875479d8da61e727a9c35106ae37ca7a8c35106652b8e1a78ae29c873dd42bb8f829677390c59d857716593d3e9cd81b0968b2d142b58b389e7700f40834ef781be03843654ee586461c026dfc6d71b7d3af675e91069dc74cbc1a8939e913b2274a08420d9e4e08347c74ed5997a08648014cab8db632aa766c6fb282256ba75ec23321d5006e2ac855f0b720954333866b093a159422783bf0766178c77b801b269a3af402f8ed50d163b347718075050e527c77286c329193c5e6d084a91b293b562af85b904aa199c335849d0aca113c1d985e300364d3402f8ed514a63c5a76ac6a1057e026c76a83469e2f158c78b8287293e10c450e4f178ac605a41a382bf0c7e287277bc25505b2576ca2c82bf06853b9621886489dc70d0c770c7230d953b3634980b106fe3b3276dc6f914393b5609c816901620a941434ebd8ab2159412a85b90cd6199c24e8ebd00be113c00d8369068e04e405882c102d20a1a1b4c36706d13b4e2b18ed18abe4cb2766c139068d3afe2b2844e9d7b01d4161828695d32ba4766851d0a062ce2574cf81165214447874ae595d22b9428e850315d52ba67698ebd0a222ba2572cae50a0e3afa766cf1d0a0e2c22763c49f086d399e7cf8b650a0e3f4a732c6371851347628d852716352a6e68e85050a3e2a6a68ecd1d0a262a62729ce571ca63df272bc5050a3e2cd2729c513164939266ca85030a3a2ab2720ca0f05cd386604d809907190f0e1e196189bd316bc32946358c6a18dc63f4de785460e3263ac63718e9373e6af81ff1bd5372628a87c29b7f1b843718e3c9b1325e438d4d6b8dc215dc267940f0e3135762af80329ab70dfc09c83449a9b132cacc4d4b8996564269dc37d2c120d0a69ac8cf266934b61ab87f89a43142c7e04d058ca6233c29c4b2b8e1657fa55ed5cf0ba529762898b4c8b83170452e4ab7827a0d124d9c6bb0a6d23564d992588067158c0194211807e0842426c63719a1193e16886e3108907ce37a88c28067193c0f980331ff507ce0f980330c9e145c7c941f38c9e00cc0f990188c9f193c99681f32015193e0198ec1109a145c42686cf03e615647f8864f0e7a4e3441685011f9e34e40ff925909c60bb2327cce71b9e379c32785651b4521360f9932d1f3d202e40584e48f5314543d9474f9ab627ca1d5d3d9105107ce0f980331ff607cc1d590068c9f1c2c77243ab83e635240f98fb703e615643a795750e1616bcaf383ab1fbe162401985770c9e07fc3d48e4f24522d321d5c6cf1fc60eac6a647f98dc2133c2bb940f27411e7e21e95288e9f07cc3a785590f3e56f41a68eeb1fbe40346ea8d4903fe3edc3708577274221d443d87b50fbe2d3476883968f3f1fe46a443ab9ca63eec1d58dd88e9f1d3c2ac81390fea0d343cf81f30ff216bc38586cf19be34f46808cf31a5e0b4426786e9199a1af442687db0f661f041cb82e905f2048c54e47f98b5e1c2c3678e4f1fbe37547db83ab83fe0b4426786e907564b5a3fad3f11bae162a3a7c5630f3e1bac2ac85af0cde1c2c36781f31a5a0b3c3a7873d271a1fd417381ff1a7a33cc69784cb19991fd669095551c4d1d3e6e38d6b1b7236a426594648e6b0c8c444464f83e637522b9c1ff0e6907ce01981f30ae63efc2868b548ae700cc2b9957503e615643fc874f1bb639947f985630fea1b4ca90864f11a91fd62b295508c9f4c0c41388750e32193c3fa8fc091ab3e9c7c2850716791d3e7e1850d16b107ce2b988d5157a15642b1874f03e63dec28c8b3283e714040f9474f8d9e1c24337873d0b5e55d43a793030fea3df471d84cb28f51d3e9c685af0d9e55d43a787091f162adc7224abd91aa15cc3fc80330ab2158caba8ff31d8253a4367873d0b5e2af459584cb0a322ce456c8ccd85a21ba44224b2b9f0214345944acb8ad63f5255ecfaf1c923e3455bc2d10dd2545246ac03311aa156438486cf1d821f0c9cb8ab70e121b3c2d78dcd1b82133c3fa882491ab1fe455e47a9a89e513401182e12b651cd6ab98ce88ae7156401985650ae634543fc8ff31dda1cd43d4952111aa2b2c3698dda9597209cafe88751f7e) (ReplayFast.packedGroup 6 0x45487e80a30142027c00e862702421bd4188808a830f17b4162805f00b6189c84590a3213e14c424583af030e10fc3f987e909e610120c3d0a300be427c02d908b0a6201648288021001a116422f909b030e0fcc4838a10830f017c84f805920a20084006845908be426c96983f2822b43f452c8627125e1bb405180a10cda022a086c0a3013e1642032c17f01ae0ebc24284ff0a62061c43284410fce1fac9eb87f126d6234c099843f022a0904121806500ce0432497c05b00ba565431389b722722524475898111ce18e4969896e91d7003400f820f00ba016c1a88995125e44144754949801a007c107805d00b628fc4c5890b129244160fd9104a273003400f820f00ba016482f90ff21ae09b489c90d70142025411a82cb221144e60508095059653a2882d0ab065e434287eca1514b1418e06b81872209285631389f284e3416c868827121f9241e0518095004200342a985550aae13041fb8432858b241c1628a589417028c04f859294030cbc89348e38142027c02e805b06060e3a162c6270dda1c0402c80a1012a003402e801f0c4e28044db820f21b60b141658284858b0164831805d220209b416288e3046a4432500c6ed0bda028402e801f00b6189c11286210d8e28041a4812a9403028400f822521e2003489c805d220208c450093f51415280602e910103aa016c85a805920c6028404f826d142a09141968a00920f584c51c862d120d586e51d862d121145068a085f121e1584e47f80a1001a007c11390f1046244e610790da948357f402e910100be44e48a08651149e539c52054d98c6e07eca6c9410ac1b009c01282e2907f19c438586d3099e10f4666883f0ca5582e3858671104d2236337888cac1309f41518349032a02c2912c6372449581eb0382511e11581e01481432c4947e68fc8286abff16e4012825505c21e8408e8349093a050c22755fd80ba017c08e54bd87da52f2afdc25508fe57ce14495ef81860202af3c3410d9536261a88d891f19578e16a80f105d1569624e82be95472a8c6e9cac701f229926a1d5e31b55337e36e896725ad30f661e8dd303f2337a3c0c03f0f020fd2612cc252b4a350aaf2c6b905cd578e0fc8cdaabbb04f46a75419a83254faacbc6772b2d574612a940c968b10d421b8b4508e711cc1b155cf8b5a52fa410c66f1041302660480f91f212eae5f580f7175556fe28f8b5cab7b18dc7e055b58a3e2cba5a2c0c5086d2ab65568a6f01f22c6a59dcb3b168a2d42ad9c6f5063d542e682843d0cae1adca854d058ce210f468252eb8b7e199a44ec1fb1139384e3738e12a4774ad491d82f325d556be0c59470aa8306440c59540ab4f0d040469602ab4316fc3458666ab330dac1d1559783fe272a427c011109d564e01a8086a55b04bc424522583f6272a871c68b2ab925d6378868b0c39060e4ba90e282ef05fc0bb818324490a3614c8295051a4ab2ac8c043008e4272ac7c1db063907662a981d8aacb00dc9ac43ab899616bc1e8889f087a0eaa9bbc35d05ae0cca8b6c4cf11793bceab283488f6309541a383430d8e03a43d8866a8f5f09c405b937685771ebc15d4e7582ae05448b64e019de639d41ae8e00a8bb12ac34e84a30e554c3e1558264a58b1b9c10c945ca57f124c2084ed98ade4cc49cb8ed90e3147a69a0872a86b325e41ac51db8da2209a74ecedd1d3a3f528ebd1d7258a4c3c2fb931ea3af475c95f85ef258d475e2f985f12621456e8ed915aa2af475c8ab51dba3d2054c8ed51d7a3ae054c8f2558b99ea562c6674ddd9986310c0ff8c2a9adb07dc0fc8ddc99eb563cac88cc099ab33546b681f719e933560fd81f919a956463148cc6ab1f18c431b9010ab174064316901e8a6714cc058557f824e4252abac127211d0c2e115822706164edaab9c02107e555be77b8100aacf4d8418e555ba9460972aabc49b122d554629681468fc3528c8ff429b85361f82a99c099015a12fa601c00f180505160cb8144aa3f066c08f551580aa014c8b74c03804a0fca5dacbb516f2086460154f18b6e18f42f242a783c60a9c11254eda9d608ac07380ab024150be11580ab023d2f1e24c83b908252bae57581af035629ba575caeb034e2f1a9bec2a528c64d3a1eac3d5294e17a217dc043008a0bea2fec6290bf92af6157822a9397272c3558abc9397272c37d52f18d9a5272235c46b26f93da6024962501c600a23eac5f70be24bc23acccc90ce232223a8c6751ed101c61d78485008e015c0bf87590ea21f549f9874b087e50bc0978070a9d74edc11454e980ba016414288e2a9c3444c2098d3f004e0c2c11454db890a0ebc200426184c209740f58664a9af1984a3054d38b72199a50fc371065127d650f89f483af0d340eb4a1f9152143450f54cd8b7e1e82a63c9791f1952be333823d0f1d4ca60979328a95b03e448a548dab4e13baa40c2d306694d969b2889ea8f71c3c16986bca8cb43ac2fb911aa8bb0b5c1a782f695671e8412a95aa8f270f8c137435f83a21e4c559418183020d7a6f4c66f1bd149263309248910b19bc44252cf81824b3a753c7091d4d3ad63848eb4a8531b4ca8f45a58da61692086c0430219472637691c8a84f1b3cac5540f85860b040584103807a4e0c08153e98dd61c9c15893f0a7b3157c08253d18de21a5c39453b5819e1cb29d9c0f90f35)) (q (ReplayFast.packedGroup 6 0x265e49485d4932b56c44638fde9317009400981009313262407a80f7175126265f480f31b61260e4c18bdf01e6369a4c1c0f501ee2e7a4c0c05f093652624b7cc1501e637aa021c043008e473a4b6cfa90ae23f6a4b2cfdf2c723fda4b1c1971b89252684b812520f1250e377892f924e0c62492c6bf218d242e9b195d885f30be427b8846921309543354907888e19aa380c70d0da2367a18bc6c70d7e0c5a202c4050e020d5c1ae8ada91ff065480448fd89561a8424e866a91d7413c061827d2929239e2a0814691c74edc113487d853e21f246bc5b90bd1234e1a282648c2f184c30b48ad8e46197c365474d88561d32186c2dd01ce0c320d9c3b10365229ea5182648c3b16fc330861c9113183c113487d84f60b22432c619090920d60728f84903f1f24a40481d8c0a4f8a328c70b0ca11fce2ce859724e91fc65368a730a2e29f23f6ca9f0fd719e458847e98cee19d468d47d18cea2a5a2fed53f106a17f23e7ce011d620d3c73047539c020d5c1a88df48e0310145718af6880b101456c45fd8b5a17f234fc3af1651010602086898aca0412336c66d0d122e2407b8b808d1303cc07a8cda8cdb2a6453080f915251946386870f1d4918ae8ac920c8c3f187c909845f22bd187e230845b22b9186e01f83f68af700f4084453395062a1c07c8a5e890b12842094441869206541a1443f94ee2f9407b8ba4884f41a482e823320b1106e75e9122880b2afc560440392c643321d7d4df2af62eb21c7c23121c90d8685d823121790af615e81af034e2dba15ecc71034a2de214bd077210e08cc83a418383060af414b82bd21a50d661ab8c7886233a7c71f834f1dbd0b16618958718e50af60c18235046243a214bc233219d09c6236853f2aad09b63388b2a84d3109c2f1424581f24e72121c1a510d21df40ac4003800622b428989f884831b5c43141d386b2494a0dbc43d0ce236bc29a40038006028c0108a5908164b4c2094187a73214ea0c0c6c30d8e186a0bfd3e70cd104ce1698e1a822b23f48ea410da2fe490c0aa91e281af133c29b40038006189c52c80938dde1bfa032c15523010056a0b932e8007019431380150006017402d86270126018cb10836b06920e6c0c086c30e02291a049d4b9000501c64e6915a8007000c049810d126a035c1b5800d003e189c10480710e6a2492086c0a1013e018c1c240d78126000c03295fd0146028404f805900ba016c313838d071e3e6c0c086c31482291c08a8701073a23fc15e823311ae41748588153217d024e00180650142007c31382250142027c02e805b12a60434378838e80e3016402e806784e2019c82b826920b9019e135826d21a5000e03295fd00be0164027805d00b6000c0db887d12da293c4cd9621298226240c3834f216643fc82f912922124264120823f048602dc24283af02fe035c038809327aa10f49ed8067026506de03280a1003e189c0db86eb03a616dcac241d38ed257f405180a10d3906de03281b7148a060605080652bfa028c351801f045a06048a041b7abfa028c050869f29cd061e02e805b2202280485a41818be60452001c05900ba58841438002802b025400a809f0146028429995fd0b6e187c31086f10d3d043636190a08117017402d808a80cb017402d810d030e0194045c37b2b2901960c3810d00ca0b140db961b0bde17cc38a82ef01420164006805d003e016c3138889044e083c86790e7215a416487d81d304da022c87681810f9e0912045c715060a1c94848808b21ed06de050800d00ba007c02d86271462291c4c189b7132e089c47f820f128607ec99790ab21a2433c3da832f046606da0c3c10d00ca028404f8627030e0a5c5238a49130626dc1c5899706a20284006801f044e23fc10790ed0462435a14bc187021a019416286270be60a5c31689090142027c00f89b70716089c48588e711d643b214bc0a1013e007c51d8a3f130226dc1c5899506a2089c8764187821a04c602e805b2825043603282c5013e0074006801f021a04542f98965114e048447f820f02620444118908e822b028405186a10142007c1168186821b028400f822d021a04540c3d0fb0bde291208ac715013e017c00e805d0be628c44b281310242045445381112126427c8538295090a0ebc32886890fda100a098c5f313dd043608685f314890436050801f045a027c00e810d12ca27bc09090910222229a08ac63911fd043600e809f0142007c116810d02424242086c0a1003e08b438a808b21ee1c9427c805d21ce016c85690ed065e0a5c0bf80d700be43cc242805920b21c54023809f012a013c086841529b61f9c3f587e927ae1f443a9813106c202d40a78391038a42f2086c9a30c5627aa045c05b215a05fc02f90f3075e1214010800d09fe14c42bd881f103a1fa43f88401087e105420d845907e643ba032c0a1013e017402d90fd022a019436186f5071d019608681870116045487e85ed058a028404f805f00ba016c31383110c361b1c2df838f05de2934032914509fe27e2032c059009e016c202865120d6453c03290b8880b017402d9063215d0c4687e8310821b045487e805f00b6189c2aa8553021a154436086c50d921884471870113f628a428089dc821b43f42a9810c8623028c050805f00ba4f9a045d0fd0146027c045927b030f43f4505408b830e) (ReplayFast.packedGroup 6 0x4af42f992fea4831c3439e51d5a3aa4902962c5ad132d4ad633a85ad26c94a5e4548049252e2e3405280970ab6073294bc049002e002c0838948a4db49b494d528f8dda1c0a502ca0522154a2694d928924db17dc9504ce38b7e1a2ca83462184b60d2226ac4d50ee5060636386c30d9218846718180a3db199433582ab2ab54176154905c9cf739ec2548e88a3130f7c2f14c3d8d660ba435a86bb24d9302e32186fe910b16f40ed85e482ab22149af8de8822b309461e410d821a04520a9cc0b02aa054c8f64c0ba09e05448c44bfd97fa2fc42bb8c0aa2d704bc3ce4dd980b652aa086c10d02ae05448b54dc7ac5a37646e3527b8aa6156c26d46358c6a3cb431d8cc0a2ef014402b9176a47f1b2c916c54909363e9a90fc3430711484e2828fa09df7358415a8efaa41b0ad46af4c758df231d28f5c4f909ee4b828eac4f709f24bea8e7ce691df20d3c75b51978e52164a5eacbd317b614145ea518b8a0a145c64f5181982619c45ec517fa5be13e49164c759dda31d477c515f87660f7ca69845090d716e44358c788af741542bd85e8a2bb11dc1b1515b921212743d05159806e083a293c5270a1e2cd28a2cb6512de3adc77c8deb211640aa8a0d3b31f253aee384870f1d7544ee996900b1fa614047cf51398cea1e72898c5c704a6199a897c255050d44a636980f9145d443e02e921e895b10542565105813202b426150ada51e462c13592969ffb16b40fd90ac9bb337642bb8db89f633ec47fe4f1d8ade15ac78e5103a8920c7a2b9c573188a44060fc81fb19d11f5697c87d5256943fe4c48a7b21fb03e455c4ad7a1fa43fc56b8505159143fe283851f1c7943f65638e230a2638b205fc483017d3ca606584c2960f2c04794850d160d43ee35982e89b4f369c81550f780aa01448cb50e7a82e08ea86bc25529a54346881945e9e372c0459b8f1b0a463ee2863c4f309ee48fa68bc6770cea345a85cc1fb138e18b4ae150b5893a245a2bfc6f30afe1caa859c38127a142c652f8624a15b18b42ea50a78dbe15bc9d04b29869e2ca41cb4d7b8e1a1c3c6bd44a7869e129c96248218d9e2082851d399205d279636689e49cfb0d6473e50a1801a55ca10ec63f043911767cc86711e7d02e605c845ca13f16c47094dff979a362c0798af49b6712742274bed82522eae093906c964f0ac41c54b1d844e52a415082848d3f19c46d043af875e1a7c5f680f31b692abe01280130211260e74486751d5521ae347816a84d310ac13447a9825e1ea43cd447d93062c7407c8aae88bb117423e886a957703e4ae38dfe94fb29f45d580f501e636ca53ecb2714fa03e455d509b81e6422a2fec6d90bf925be4b78b64a1331b1c18d509385a638a60fd8e28a117069409950279d2e2f0c07c8d809dd352943bc4c05a04e19bc80d4b4b96ae19bc5b04a7994f23ba460281a5169541ae5a68af5035629ea834d00b279a3052831c2fd070d417e0a88f8ca0bb1b0c36488a6a0b30394a1e505186ba1c72804cdbf0dd239b24d1c2dd13453fde370957084eb19cc13a489d8c6e2272327c7090c9d3f6e2ca899492eb16fc4ba446b892211aa505c49d29ad05860b08a0a9f370144a8a414d83260532239c0c508e53e1638495489f030df49c046a78e1a1a9a791c03b23d538a63378e288d671b44359464f8da6193a666c6d319993c7e2a995889e233c4479185711e3d3d3e332866b0942443a783c20b288e083a4b1c0c106c515362a6896291cf0654a3f4167832e03740b388e69dbf3b7c20e841922653b7e897842122752f2e35f86c713f52bce156822a94f329e40d381af179529e653c8af29d7b15c475e4ecb868254bcb0c49538dda539c4a9821d055e470a761c43927f210da75ec1ab03a53ac68ba9581285907b611181ec9d4b1b841a8942b12f24e82720c6f32bbe0b641bd94f89b9304bc6e44e3f8b5a384a70dc38111e538060f085dd063937fe07c81589beb54fc6d7d4b310a936b67fb812f182d369e80f867d20491ebe11787ae84f301a499b82789b3f07dc0fc8dda9a6b1a2c0b54d1d8b7e170c1324d1b8cf2209a66dcf810a3e2ce263cc66b0cca31c615586a0975b2bf42878d1c95fb2bf4289851f1e0d2bf657d850515f908367a7820c974b0154a054b9f8ada41525c4c0c703992e06b0683ba91c755a4a01431b86320c6c15688e2965710f469a865296534e9417b4af78dba2b8e366941a95b707bc9934ad983f6174e369884b0e2620bc3de95e50ba52b062d586ab127b24f43334abf8da63b2a55ac3510e392a7e1698e40952f182455e4a8d8de2160c34a8726936718a436c93fa866b21d43e3881313660cd2541d13308ba44c21fac03d2a2e0fd2017c02f0062436252fc3bb0815293e04d9420949b36341e88d8e887f10fc52680f501f22ad2526cb2101e636b2524c0c10109291e378872a948b2a343954a3fa69a28fc2184a41869e0d747614a3f8922113a51dc0ad28e9174639e86b10ba128c612a95ff003654da514c0dd028d284601a9546941703740c58146940300d404049fb8776103a4fccf531bfd11be3358289093a11ba4cbc1fb132e0bb24f7d0bb217e08bc85e49dd867e237a4e6c25505110f061e08454910f20ac3da88870ba526de16993fa871f45441c790fa9347353ca06836501c652a418f489f87a2227a4cdc6b12675))) (q (q (ReplayFast.packedGroup 6 0x51d408786cd2c4e535cab8557581820a1aa6bd2d70f7a535c3894f278c76156c7934dad9b5a3ae2887c6f106d616d42a996010e52065c88754758b6e51d2793c5211e4d523e062828695fb0314aa7463b95fa18eca4755738e1e1c2c75955718446383a06dc32b01b613baaadc0ab2c09554e36d86d91b79552624292310e4d551e1ed85e2aa6f534c08e952f8d22113aa3cd4a928f1395e72b845caa2b1bcc8818882aa0f48240e183a6a9f31a7c6f254e98db63692a07d4950c62503aa72c19b063d530637989f50e520abc18f4759a98218c43ac54d79e6219c478254c1a03a19c47b253f587ba4fd2a3ac3e90bc53c9ea3a8f268e8f1d1c7fb54b985b257da339cb610ce62a82a55cda11bca10f46e64223844652962ad8e528e3751b438d549981c23ceaa4acc970a0a329aa47c51b192d088e11194850c6240042858fc6a90b2a3c2928513193d51fe013947ea8bf0f8c2f5431b815e104a06dc6bf0d8e1b1418d80db023602ac0cc945ea8ff0094009886ea8f3089c1508282a7ab0e9406382c89e5f026c05784c08c5f18bc63f86311e5d18be31d862f198d088e9ea822327cf1e4c996518b803256ca591d18b27cd088e9ea85b70006189c11190530bc63b6c91093f484474f542db86f50c4e51e49dc95eb04462c8aa3cd3d50b6e189c2f253f58b6e0fb49fa54758c7632eaa39c09d1d8521be00186270a5e21bc2f1545f8b7a089c18b543f844e3dac43f543d978e11e2593c195164d5086aa78286a8370a841855417813a02b40e544c58de6576c262834aa8274e2c77b536b8de60e0c2c2872a9eef4dacada8f76a81f56fc7bc85131641502e338843d2aa53f66a5494a105053ec67d88fd884c3098433453fb825e09b29fac4d91be14f9e646850b19214f8e1c080b0a7c30ddc1bc80b0a4272ef42bb8bbe925f0b644978344a2b30a0c8ac8286955753ec55585131b49336e9098cdaa7af067405853d5928218dc6538513151d4f362ad8c96a74b220c2519184a7430b641b294f91a9d4e664a08637194e250431b850b19752976b078a5d1f6d4e0626787a884f319e413c49419f82144c5ab434b85b20deca9e831f0b0a249c08d834b004625029b5c5130a0a2c7a9b2d32f283a50aa9afc56520794d4e16c95df06f64d16493831e8d2f1a5c34a80b0a6831c244314f139a423fea73ecf750d9539be7c985171ff50cd61ae92990ade04bc19a4e118996202c3cd4dfb9e2215bc2bb8f1290cf15bc43341d38ade074a520c0f914311a36346868f01610d661ac8dfb06b2290473743599cfa0d3c1ac8e1093af275c0b5533ba946098a99bc2d9032e0d12980d4f7063d3cb636794be9d6306bc7584df585a616b43a74d958d9a37d20adc15b0a752a0e58293011e4e143478c423f847e37924fad45d0e5126864d0810f266e27cc3138f2d13ea2a0c6ca53379e664cce9808f270a163c62993c2d3143127d62b089f4805b026c016530f81364d4a980c55b1341071604e80ad038942ee09c9208837f06fc0dd8705001604f41a349e9aaea42ea00bc01713d2116c2309064a5f7161434e872c9ab716149044ab785b20dec6ad8ab70fe94b8636993429e4b52141414f159e4a142c78a50b18d8a1b248584a69960e29a2887c08d028e0b84b01400b8016443a6ecc00b1bb13d3e0058f4e91cf002c4734ecb80163b2a4c0c00b1301170600585c0a52f002c9f0521180165822907c00b2c0d37c60058df090df002c43751e9801647a2784c00b1e114826005940ea39b002c9a050038016400a1e1c00b07850da600583689eeb002c7ba517580165862879c00b2c4914be005852ea19b002ca3950618016523a308c00b0c213c8600592108163002c0584f1b80164cca014c00b0051136600584d89e1b482490784ff23992c1e07c80f5154d2a0e56c8c7e94570f4457c4a1589021e824fac6751e09275e2bc862491df069407988ee93433c3478c85071609267e0fd85ad05a255b4a724929925245d21d5c265261e0aa43944155942a0f4421e83ab145605523adc6c11f4e48b43ad494f8d22557247ac0c5097d22a612a95ab1211225e0438277006e235a33fcfe3287d043e0878553112e3c9c33f8f0c914b1b2c240c00b0901225e2aa810e91231a2ca66488186fa1a4c3944835960e3c6a087c70d1e4102a63458892814b1c349a2404b867e0522024c0c728f1006641a811a802f2a0c830400b93ae00640258049014a0c84005889711224b4c4408017009b13e48484017809a012c878400b93ea156c08780a5015200644eb8321002e002c08388a51152141c4a78641133d22a64eb89a125a623d2087c01913ae0294190801700161bfc37690cd020e043a052c8a9014a27d2866c55b13e9043e452810f0a0e23d23a1c6710e852fb686091210b36447a52ad0f521be08bc88849d793ea156c4548a550a3e275a4e1c0f31431269e3868ae2934b4374879496181ea471a052c019001601244a48017014a2e324a7c10f1386253c025804902224242052c1c10201025e848822f211d006600c80a5012e07142af89f4920708bc4d24019934e4bec45492970092006448190cd17da4b82481c9611152240c025804925ff27bcabf81272aea08bc84850cd863a190c195436186c2433297dd2970656024c19152f98a5a113a970c049211a049483852bda602) (ReplayFast.packedGroup 6 0x2cdc58250ffa1fe0d123f4c7e92af52e2e0d78b8aab0f1aaca965585894631e267eceab0cee33f25c5c1a51715341e68386771dd93d8633a87128ea33d843a8557b9ec619e46aa55258d9e573a9b4c34308820e32983ce531ccd08b6057822ca60b01ec0144a2b95f628ac58152b98cee35224b6c5c7090225b402e8f42a56f02bca924f538be217bc95c4e73aada4062431c6ab10c527e604d809d0d4125b625584810cbe02849b44311862227e41ae8f531ce51eb638487ac883f25b495b4407883e101c983841d26093ce679c86750cee342a203c42108324c4a1dcc3b9080e31e2ab6c6751ed9557eaf982829e73348c33c8f388fd719dc3f555478b2616a2a98cb170cea2d5aa96c6cf2a6154762848acca9c7104c2184ea38e1a1c3c75154d79eae145c79f5437a86e3f9aa5dc5771e214da62e28f4326d21a82a3bc4450cd54ff624d8668a76b0f447cf4fed9a2e354433c8f5e92db25b47f6856b1f954ade4b69004a5672a8433b8b56a26f111408e4ac5958a08645894a6794ce10961ae8a7e884744dc211842522654abe1b48fb4a417086453b462b922e31e230fc61f0c56482a938d073045e41d289bd1370842453291cc2ad061548a6250872681db5014076513da39a4ed287fc92706292cde59b8b4c96030a9c54b94d2906b2c0441a4da99b523cc259bc4a9162d2c065808b36a1df43c420c90eea0bf417c2f885f325e5417e95785ef256d40b687a842121dd23f647e86669fd315e4303911c935b44d44d6913c9eff031c9144f7b855609727a1c6670cd2017c24040658432019279ad33d28ee0e9a795c3ef1dbd06e605a81b89e3b43d420e90f09e234ba491c82f325653c1604d80ab038d097e13d825e9bf7102c76f4b4f9bf63c4478e8f2a966f2d3c2918509166d2d3e5a785111f713c0688f841d22353b4e1f484ba959712ec76f49659596259271cd147292e5572709d3cb1bd3547c3954da9a9c63cd26c8c4a91ed925967db900d0aee2592565d639159625925fbc0af27f9032606484c097c30a9434e4bd786f615fa2e0d4590b8237c2587cfe920be1e6a577c67525e12b9e37d85d190aa200c41585d095a7017402c94ba95631adc2724a418e1e2b8a3b8c05d00b20a223afc5b10cfa384a2d9c2d114810a6621e87711bd21d7c14c85b295532aa428d850f1b492aa66c885051b1d2a9673a850f1e092a1654285210a1e3d0a542ceff0a163c02535c5210a1e3eca34fc69f15c5270e3b0872a8fe3133c9f346738a5e17a2270c4e10ce62b4c2898e388ce713845b0851f0a26138436e82451ef61bec42a87b50ac62bbc5fb44e1a9ae394c2708bd7048a1c2c3398af689c33b4c12289c30fe2156c55586dd0df621543da82d119be24540f790ff11721384a568b2489c31be48168a6d043a13847bf8a768fe3270c37c8ed30dba091437d88550f6a29ac3f88b25295a2ac2535c6dd0df621540e486f9064e1c2c552856115ee19c45358aa9161e337c0d58801150a07bc9384aa5954a50642b08ae693873b4c1228bd70a26147c36e8da513862f725ebc55b0a4a147c76986dd048a2f5c5f089c31b512f5e2928ed30dba1c2c12286fb10aa1ed42b08af70ce2366c48c8bd693870b444e14ab18a2e2ac2a7ec1fb25ad34060d38d00a93306945d05495856a34daa3dc2892a3a0a2a93bc70b15ed49c693882b3045e0a0c153927699af561c16281f919ad43fe36e870b0cde2b8a787d0ff13122c925cbc671162d2c1e5838a69172d3b9e4d08f0e980f16c49f34a63aabe298a5d0cbcd035e301a577c9191bc91f3e5d0952d15de3b9a00ec01d0f9d5066369960aa66f0de499b51778da651ea804c6db2011266e354899a89d713aca4c404b832a012a492c643124941762dd9546a0b3014c8bb433b86764172187c30f20b10be637082f8a81f1b4ca0c4dc9867e569a3d7c28f0f5d250e3878dc888df11bc33343218642250a2e8c6cf0ba10d7e022835e817f0a4c05f521180b248427c0c0ab1f01254e31e8952965719c4595499b8e22266a9f3c6d32ad93da6b108f68846f1c3c11b520fac42483a784d6211e112e865e48a75035e3002531ca63174142c636090b0a73300f41fb5061879e0f34585437d86fe0df4830503986d627d2122ced304890a065258771146d020e14080829c4b56f465347598ac240f2317c6dd189d09163ac855b15561d642ad940f048a29ec2898bf8848b088c3178e2529fa3ec41228f99164a1174385898909e90916111862f1c4a1be41948fb105a2041487f90390a0a09127d8ce2b0a3e2b52122c24529fa39d2712cf770c6e5252523c36b148d1d66b14932d0ac24e64317932d07c64f9c3ac86271f623894abd4fb19f624f9e31793e7273138962aa8e24ab031c2c80a557b8d9a1c4c16887bd2c7a0b9aab8ce4f0a2e38aa9dad3b5074d3ec61118fb118ad54861118e590c6e315aa6bce3b0a262b52a6ac50b194d49162858e3aa2af1b6c36e8e349f6318c472e4e759e9619c47e6419baa423ec20ccc19b03321caa3e7c025001e3c24879824d027e02c23a9c7530f9d01968ab8e7500ca491231ac6d90c6925b64b6856f29a922f626588bca8eb40142928b5ea1f70b4407c83d121f55086096826c8c6b1b6c36e8e368c5f18d43174f27a8420a0a31dc2d1048918d631d8f270c6a189c2db85e503de)) (q (ReplayFast.packedGroup 6 0x2b8c36d86d91b7a2fd434f8f788aeb48b433243d5a41a436a18bc3d50ac60c5a1eaced1062d0db62dd85e8862f149c10e852716020f8c087831706ca0db444b8aa907362fbc2f485eb07aa1b1436386bf114e15d25f7c897021e0c5c1b28371190e304a554c8970a4e2c041f1810f062e0d941b88c871552304a580c10f062e0dc444b8c8717dd2aa6580828289a71b1484c43178a4e225c0878e5307c6134c2f58caf062e2aa465785271ca60f8c2698897021e321c6848c130bd20b0c36285bd09de28049684c13982621547664d0985b2353c2688d08995f043c2938e5307c6155426994a5112e32bc675c883274a58242c54caf9ca6149c1f184d3294a321c65788550df6504436c9474995f149c72983e309a6043c68d8ceb195d346e2938e5307c6529444b8c13050617a436286bf19b6229a609ceb50d9a304a675c3e309a60b646a784d1124e33aa684c55529ee33ae18f86bf0bd10c5e18b85e8862b50346a794a90629336e78283a6995f0b64a0694a921fd304eabb882697df395c9788cda8aeb15d4007955e960317a42de8fb48af73bdc2bd4315a9ee0c5218bc3d5062d2aa63799185054a51724f6c6f313e907b616d81ec84831b34120489791ae394c1ee95fd021e0fb42dc880b09ce37c2405ce8f1ca518761b89185274a4daca8387648b670f9c1ec90028a372c0430e42e385c649046e6410f821e158c768810e88bb0f8c26942e399ca19e46d0410f821e3ec408782e3190e146c7cc845d24ed146e36e82e3190e146c37d88550f6a4604a5694f88a3753ec171851b190e16ca28dc51b182516ce36e85b28d6758c4571469f81f2279228dcc8724ed0b8e28d8c8711ae043c6b78e2b20fa0b8c31f8e5d0db22edc07c83c50d3e27b46dc950e8d3f279435995c48a4303e440594ac8a37043c9968c870dba1bec42a87b511ae043c28d82d10d3e57b45548db91e1e27b228dcc870dba1bec42a87c720fa0b8c31f88d707ce2c046f08c411752086428d8db92abe154c6c0823d1b9a04bca13451b9b422ea444b8ce50cf201a48188ae288df52cc6bb42e385c6043c707851b1c550b8e0878edb190e1b7437d88550f8e1be483e864911ae043c9c1963f0b7214845f78db90aa60b8c237923f047a27b46d6902697df148464386dd0df621543da810f0d3e5764554cd29295a2e4234fcc97295a2df2290caa9021f321c2ad810f07c6235c34f84d3248a148234fc6dd021e0f8c64386fb10aa1ed45f786dd07c6155446b8c871bca372c34f4bef8bd21b14a4644d38c7e134a542c70d0e1632ba290c6cd1c2e58bc72685210df5043e2ad8e090ab62a1464386dd0df6215408786f913b60fb4aaf8ceb0ab6587c3e39419047a401c83e82550c923aa49bb8bef201933ae2ad8d928a4319c4999410f8ab6321c67585211c1e148408786cd0dba1bec42a8d091a362a12675c55b2c56321c6c98e4f0dba1bec42a87b52bb258b467556378df621543da95ed0d6a2b8ab17c6d90dba392a675d62f0a42043c57b8ceaac5f33cc57b870d0aaa34f2b16d50f2bb23522657c555195d58ae2ad8cbb0a4231fab13cdb7025e2e724f6ca1913da0b4c6fb562586d60e9c9b895410c214cce06988549b5b4ddc6d694269b27364c29096368a4f149c9994bbf8e1e2efa30ec61d0c91588e12a846eac371614058561986220d641fe87529b7357ec01c89cc9b2736e42878d92ac2707dc66f4e8fa0fa235c37c8e8ea84f1e3c19c82d71add4c06a5482211e49345eaaf8a010136099267ad30106891346a5484d099db19d433b8cec984f345c6134c1f8dae1c24a088ae310aa309ca138675183d321e313907d0489309e6138679190d333e67a8cceac1f24449db560b84ba098ab04c6f301560e0c4fa475b8eb60472b03d5fd0ec94f8e1c193e29bf737ec4d056059e5e1e2aa42d485152232a42868cbcac072dfc645806918554836878822f2219275e2df89d699eb483477c49758c4e25d467a461d8b721bc4345861d13ad56f65e384850cd11d9634986910161020e01b808281531bc434580a90e5256f43b246258b7e1bc434595cf1a6a4d343124fc99f9233029e8d4a307550dce1b993d0abe73d9433a9010ab9f1a2c15392eaab8708f4adfc43b0239543e67b86791c3d3fa6378868b1a6a02a4394849b06ea162a5f7c68b1fd22c04a874bdf97de2f742678bde8c5f1b6c317461da9a6447431f82a70c393fa67f4864aab7b126c69a55b58cea3cfa5f7c4cb09922fba95ac3d1256956ce33a8e1e9f9319d46444e5f9f9238f43728e5e9f931b9c3748fc8910b08a45808884ab6330a433c8c88ab1341f446b8e8f87c61922741ca8b0a26328267dc70d0e1e33ea44fc6fb15c6215438686b10e1e3a8c4158e8f113e3a0a97dc627026a09124b0c0ab015a0dd497d4111843204444b04f91ab12357a7accf9107a23d628cbc68b25d602a43b7824f232d48fe37885bf015248fc69a52b9a5723feaad5d0250cde4062763cec71d854fbe9f4869ca76b1b3c9f74f97a76a3db235bc8691096202441785d70d6e16b42728f96ab4f10f4353533faa6e0ecc08e51978b0a0e12109d33f04261ca212ec25d23fe02ac0578693232e1cbaacac6670cd217142274de9a80a37a2ac4c6791ed955ee5008a11013a538aa97d55f0cd6199c009952e9eaf3fec33a8f56966f) (q (ReplayFast.packedGroup 6 0x170c0f649758b8a51da492c92518151c6e38a871a92871c2ca0541bf894606fa44fc6d329fd21463868850812b0254a83486b86e2545241fc6f326a51fa6369899e8ca702bc435447d829e11f231dc05b1d95187606192108ba3157c89d451fa8360c7a069c51f043a14940698563265a147c10e85250abe034a292c6f904460914ac5846fab9e25d2069c51f043a1fa406985251f9211bc31785d115c61b6c653457f8c2e202a237c21d0a4a3f2428f80d3110615a48c293a506e21fa49b5857f0c3a11bc3288ae30d9a1ab436d8fdb16ea250c63045258a3e034c8c287e9043a149431d862f0ca6489431d96288ca740f43b789830d1607ec16989b32be518ee292851f01a6220c2b49185274a0dc43f4821d26d615fc237863b0ca5187630e805d001a557a329d2250d9a35ec57186ad0db63f6c6bc8943173918ee33a903d137e1872292c51f01a61fa410e85251e2518be9d288830262503499b9209049a58941454525910615a49d2918506e24dac2bf846f0a4a3a8c3668ae30d5a1b6c7ed8e9912862fca292d03d14721872237c131281a541c00540d38fd2147c10e852508de3f24069862f0ba31c3c63340d39f920dac65580d318aa1c2c31740d39f921b7437d885501a62a1457b40d38d9a034c616446f8a3e1fa4292863b08de07ec4cd85d12b66174a2e8c51f0fd2149431d846f03f6337a237c6530a3e1fa4292863b2c621dbc36686fb10aa174423785551af62b8a2e8c5171b360f442e84653843a147c3f4836b195640f4292863b244a087428f87e906d632ac6f2870b207a1aca31dc21d0c7639bc2aa8ea30ca6455c5714653843a34847ab463b86d632ac81e8e5924ee4052292c7e90a3e0874292863a8c5f18bc571463b9f9218ec41f855b0c5e194a41fcc410df20dacb1085531956372433d8cb118ae32246538cc90b5e20fa31dcfc9187e31446ad86dd14823192292c51f043a149431d889f118e1bec42a81fb0f6a4cbc4c19224919f52cc6ba489f8a4a1dbc31d821d0ab658c4329476f8cea3682329c553113d18ee29287e90a3e1be410e836b0c76154c655876f207a19ec32981fb119e191458a48cf86d658846a046539bca16bc6e08dcd2956133c32988cf29dd149610e851f0fd2376c6ad91570df621542ad87b50d9a346ca5985249b931cb42c1858524121fb26adc6f906d618ecb1085530ede19ec6558f5f1cb23f047f29015107e16c48088d41951a356c5234cab84aa1ec48f9476f86d65884559876f0e5a25842c192088fd308743f48fed19564894684d597185132ae6208fed19092bbe6558c390db62bba655c1f919c932166728c3b83f233b258ac329253d2bbe4d38c3a8fd3147c10e87e90fd6330410e8fed1bb63aac11b81f71aa11fae44191850de650346e48d4e8fd308748ab8cc11bb63fb4b1b8d508c770ca4acc45259d26141474c451f843a1fa43f5851f048a18ec4268c850c6e2bbc58a852495df147c6428637043a1fa4426863b048a1fac37c8aef0a4b53542924c85843a147c31d8ffb0a163892577c00308fe0954afd82c30026562c2df94cd22b6364c346836902820d1a31dc51f0fd608742ad855f109a1c2457786372a42325c5be8fc90c752bbe2ad821d1eed20ae6558ae28a3f20ac28f87eb110e489466848878cea3dba415c51f043a406a292cea9113a32ea28fc51f0ac620ac64287eb110e2bbc68485170a49221e6428dca9057147c2b1821d0fd2147c58a903d190a504442a882b0fd6372c443941110aa1c246a04dcb843a39ba58ac47f139a496402c8079175a0da48ad86c7090204ec8a44887991207ec4f18887162a03dc79e4c858abe147a292ce85113a321228fc21d0a3e4bc47ab85252a6136b612a95fb001e004c2aa8d930d8e54d48a44d939212456c2274d178cea535a28fc55b0fd6087428f8d171e1e53626a0c6752b35147e10e86d70e122b8ca98851f1f25346e4c191411819345e7e492f09a1339fc44e8c8099d30f446da47eb8fd637b265cd4c515c530b665c851719291fae10e86f928121faa5d6c25511520d1c559849d21751fae5d687ea983f09543d084410d1a23f25d6caef1b411fae10e8dda8fd308743f58c1f175a33a43f482232b2e48946164ced9336561c5714ce9975a37b2171c55505c5311633a8f3929b203e45c34c1f843a406c5d6c7eb044631123f5c21d0fd62eb4426c84d20352eb63848b69175a1be4a0495bb2a412eb67f686f928121c2474186cd121654825b4ce651aa11fae10e86cd0fd6309ca4e8b688fd708745d687eb0fd2440460f95971bd9307e4cd85d319d11fae10e8bad282221543da87ea975b307c5d68cec983f307c5b44ced9bbe396cb098d54995f0f441e68ee6988b08745d64c1387a236825f7c3d11b612eb67f692f096d330b4662959718891fae3f592f08fdb0ca41d147eb8cee33b433a94fd19b11f46b0687568a4f1fb43f587d088bb51f45b4421d81b6087422e8526843b036c10e8bac960307dc9484aa5a6ea002a405c2d9268a0d1234fd30128f1036e72985551016529455280db190e1a7a552c70d0e1654ac7ee469f95c61b6c34f40db9016036c729410f806a345a06dc317021e1be455283e30bd21b1406d4aa5954a19c473a850f1e612aa67448da1161e2f62453c70d1a81225e387870b1d291a7e36c8fc68b77) (ReplayFast.packedGroup 6 0x3c40048117035248940fa870f03fb088c57186db190507d6742850b1d0106a66cd850b1b31045e078808b043a3d5c2858f4a81e3156c04840d39a1a1b6c58140a980de087c08b40918122022c004822301521aa406981a91b2e145c6cd40a99a2e0246048808b0012088c37c80f117aa02a40d4d225133603e464040a98cde3cf42828f488123022c0048223043a024405482d903523fb40fa81fd2b2e266c07c8d0a83fb0bec61a41f594562e620d4d5fb22921e44007819503b102a611180a90d52034c078899b01f239fc3878ae30db63cda078cd970a0a3662069cb9917a6138c4cd40a984462f6450c8f3f1d123dbc46380f9264d0246326808b0012088c069821d0dae4bc4a08867710ba1f7c04882d9015203c40d48c27188a33620d4c7912ad611fa0d0c0f905da173c98b40f19d8a361407c94d918d902a60698bc5170e1e4423f834d05661d02048c0090446504442e87df10aa1f1c3da92f10cee022c069809115523b146c293af1ce10246a08885d0fbe21543da8bc517762e64a158f8d272a227499780bb270d022e0458091001202a41bd82d901e215542ad81a103520d14096850b0aaa07d4386870b1f5507d633a82230aaa48943668ae30f861ab49cb8ca5266a32720d4c675044648941bd82d90d9a3f7457183450d5a1b6c4ca94211949068604586750012088c078855b0aaa565c91280911b5a06842858c22834334bc69e86db134d03c633a8009044603c46f2870b15c61b6c6e040f18cea00241118ced011602446d6855515dd022e0788009044619d4acb9225012202a438a86a9078a0f444c18c2116460b641bd8343049a1e441a2808b0de6088c9b58bd71e36051c4798f8919ea009443285bb0c1210ba078c0090cea088c5f786a88153002404882230152068400482230cea4bc419686cd2b2e272c4cd86a904020f1c2aa81a91b5a3fcc57187c30db620ec5fd89fd1fa23ebc078829883531554acb92f1114e0b8a0d0c67525e232e438685551ba102a600482230352088c33a92f1244a1aa41e88c9a8123068405480910cea002411186cd244a15543288ae30d5a1b6c6528c6116ea4fec64e41a1815200241118675139648940d080910d9a1aa41e885cd112e2b8c3e1883b192a2c8c35686f30d9a16542a98995087a07f49a341a180120b94054c0910012088c6f28d7f015219d411186cd15c61ab436d85551af236dcb13826c815319d44108ae307a253a2048c3390cea068491282930012088c354899b078a0f441e683c701de02442aa855b03ea1c3c6ca8ae30db613bc36280a92a5e2fd47d4823d22d507d61118555244a07d43868c6283eb266c07786a9078a2b8ca0786db09de1b2491f8e9a81230024111899b139607d410082670c9a1b3462f870f15c61c4c3e6922b16e603cc0788b230db616542a9852b132a203c09793f30e661e740488246867306841728008864f16fc6f842e58cea489411192f105ca1554753882a85cb19d411186a907a24bc464d41a18012088c0d086750d9a1aa41e8832705ca1c3c57187130d5e1b6c3e685552aa6568411e962706710b96172822315c61b6c6bc43279aee1c3ca748ae2834319d40d0870f25e232e2172c5551af50a4e0048223052619d49128c84852700241118c4105260b9433a85550ab602a44d942e58012088cacb86750d520f446104293844619d4acb82930e1e0b8eacb92f1277a2b8a149d2f119fd06a633a92f119d21aa20d0d2f11b0500260d481a1001218dc06984e105c61b7437d885510ba1ed43ef94fd05ca0bec4e6847f01860acc3ae829307290bee31b8cd9133e30ea172c21d0d9a286446742e39aca56cc91242418a5a4d320d4c1a10012034c6fe86dd0c6e36144b394fc834319d400486370d520f4467692f1244a034c270821d0df20c940d086dd15ee1bec82581a90c8a09041718891232d06a633a863701a6138454291011b5a36d20d0c0d309c2087466a8d671b5a358c38786b2826f08f47a840099912034c270864d043a19d4004862918ea2df462b8cc708de33444828901034100260d48675064e272c0fa820125e21aa44cd83d1079a0f1c2e682e506a6002436e8af70df61c3438788530f7e0bec09b83550aaa156c65643559922154c64740098402034c2708c5b189a15542ad86250012314a1a9cb7316da155457b870d16ed0c9e06981a909c231240698b6f0cea565c57b8b15183a1c3c6378dad18b906a6069867518621aa41e886f9185e30dc57b855b03510a4e1a68ab2826f1b7437d885d0fbe21543da87772bc620043b393a30e721cdc1aa83530e764f6c09b93ed0ec5090606986f91b1606a60e4832714c6410a004c1f52b2e034c27086d92a7e503c42a885b10ba1c343bb88390fbe06a412080f10ece4e8c1af85fd0bf6011c24680090fde142c2004241975e15545d941a98e1e1c346798e271b5a28e20d0c6cd0e123e141ab9349034206a412088610526123c34346a98d9a2b9c35586a9297d2c5633a90fa85c7200c36682e31b612c0eacb89a71a1d2a163668d831ae636bc37d4a418e121cf251ccea10aaa3a42515d597170d28663b78dda93cb0d8c21843cb96222c7c1e58b02937f418451549b3ab2e33eca078ae30db634ca4cfc6770cea33624cdc9e50d521ad450c49838b9632ba3a8c62d1c7d170e2e5875083db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc54a7b814714521dcc0078025064e268c35f81a907420b24a3580cb18f2104c227846d1dbe10c45d58b0483530d946a795d118de051c16c8fef0ee6003c0128327281a096c42e856d0fd60c8418b958b0c8a060ca4281a90aba156c61380091986326461584b718850c5e6a795d106ca31bc0a3800f05b23fbc3b98025064e15b4190907d11ae562432483df062e399a637c2f5299d31ae2a0858898cf330c6b68d528fa71f4c4364ae38e2655f457143eba73e1e6a0fec5b907d6155c12a87a1121244dc78491752b4a45240fe844103ea1dcc1934c638e061bb43234851899e15dc4284c5f8b72006c12a88d72c46241c6dc4979872e25e4a4d4c5d8b6e18f437695eb238602bc157840b29cd316e1b58c490e52580462a8be101360aac1d3828702de4d2a62acc4913e92ad6a638ab498a71eac3da81a123b5313607981a72725312600d8caa84eb0ad413a4bd58b762f52268c2d909a2202a3d3c2e31b25034637a93f505b20342166c2cd267109d60fb82750f4e3e1a623d1c91341311670c9400987722747764c35a1be107486d4c318a0a2d5a587c7df0f7a1f345874c2d840e08140144c2986461bbc1954c218ae23a9228fc6bf0d8e147c86a4c1da21a44fc11990f094cf13dc84e47af94ce299222bd109046643b2147c0c12a9d0606157830b0c2e182417f8180843717748a141d183a208bc3d7828f04350b1622b82c51b0e07dc6814c0b8aa6551a5f7c12920f52e865d081a729323baa5eccd23192636aa237c13108dd2e3e7f58e47043232ca0cdcb8f03363f0a172c36b05ca32aa560d1490d8e242209bc6b9026e2b025ebc3e311ad2f562ab85b921ae09541f589751e1245d415891490882091c3b98ee0945f1b4c5174bd3909e519a5e2c09b01320e125dfc607292d2eee19e9468976724449b04b8f833650da5a8cb8f16a22a524c1d1eb246613cc917404d93062ecc117804d24192ece86d84f9211d063e0c7819127e12eb648d89f929961a825d5cb99024a04a48464b99975641c25a8c2b515412bb669482b51dad2b365a88acd06ae2bb25c7c2b515e92e261dd95489307260c27c9094970f431c8ea4b778a1a329a596caeb16590a8ea4482a328492dbe127828896db311c6354687a89a21c400780250d0d2c8e893841d22552c0e6538af7a92a3b72577ca5f1dbd2b9e4c1841922152b7e28e851119192aa60579462897b4dd425e4a9384322e3a542d20b14c92a065c480ab284529ae14b8a39024a42541199090947304948524a2b854e458414249fd99de0d124edc757089d26ceaf884ee934f246ca7a499f9f4e31e24cdc4d909dd1d6e151876884bb09743ad4995883a44424c1d20d2529240e78e890312a9259e5798abd0ed1250624b887a8223005c7038c7b179e3bf478181111dfd241637787029203451ca4b8726919f125c35048c785ba4e4206dc0db114f0fa42f541d5808a075244eccc1056a354244bc2b504f107b612881ec852b18fc5e382fb090a44720eac1d5052a2e9243dd3ef2ab9054e0a9924f02a645e48ee48659f3a3dac3b4486191ae51ea42ed4a91f3a0d0a39bc7370749216e10383ed13b516f62de82050bd1214e36294bd09b121364c5891c908b55d4793482b819210c22e0d3610b81203e2a4858a900316e447e47f38e121c347d747ef97964eec2f147c789323d3a3dfc7090e1a3f9a3cec1a517e11d8e36886d31b61138636886d31b5512de27084e3096d176641885d88e83334c31690228e7721ec38e473985a61b84384812f099e35ac994867b102a206c42287cd0b5652ba0afd38f02bd0c5618a86f527411cdea3883a28a4b19dc292471f856a339236ec6dd27be30a236ec1f903fe3102282c505150207ec54946b7825e52021aacdcf2ada1b3c1aa86b71f3e0f449bd46db80324e2c08d432185b20d941908d4e8daf1d5c22a46b3a74a162c44146af8e1e1c2c56f46ab879e365a354c6cf25691a3e37085770f591a1e2b083f309dd18a633b86288ca30b643c8462983fe54b2312c2d90b7634ec1bd89f48bfb3dc41e88fa28b9f125c21845cda016364479945c1a946557a2ddc2d906f61e421aac6cf109620bca0183551bc514ae3f992a68a4b1c24270450583fe38ba270c1ff06ab1b3c1aa44b78cee574a246c09d096e538a237c2d90b81115e2e58cd6888b53746f2440994d63c521e3cd2b1bc90ee609d834886fb5614332435f888a00a2087c10f14b90d5639e95c12a590d4e22b838886734f4c1d242fb88120ee217cc49f09421cb2172cbad225d0b8e01394d0821f157c0874299a5fa17dc95d429384aa273403d807712ea01648ba8f0908820df43b284430cd109b612a847f139a25d402c807b22ea3c2495b861c848f09549b4410f821e297210fc70d177d080633b8ce483fb09543c8915b28aa0da2087c55d0b96043a0fac255299a1a3c9b441a98e121c3465a410f835218dc0878c88835306a400481ef19be00240f795b3139506a66d0810f821e14940d4810f0cea00240f786cd2a4221343848f5c8353501c087411780764fac080410f8cea00240f78cec81e310ec4124009843a00244a040d3a6621efc17c4091821e51ea045c3d109c90026048808b0012045c0d480d3244a155438f81fc81a70024111808b0352565c08b80f1012236b42aa80d28353022c6d040f18116) (ReplayFast.packedGroup 6 0x171417d47a98b7e25b204ac0990129075e07c84cb025e1ea40eb881e951f2ddc5474c3d8876472c3d94b77987a2ddc65d4c4181e6572261ecca70a0e4f3209bc351026d2b8e3668ae2986f3b5472847438b621d0a30cc39d15e642f4094812720ea511484846118c3218420c3c12f030e48da619d3e10ca11dae34595a11122093c3b54bd58aca2f52312c6eb0c4930be17a811e923f247c4054afb811a579a398cafb18bd1ad683486b51df257846f546b59df241a4384870d0e1e1ad4385902b1fea3adc8128deb0b76155c1cc87310fb236b43da9544984f3bec6684b5196a22a3a60dcaa9283d301e873932e941f0f3433a863903f6283ca7e4929925253f250ac76514292fbe53b8c0714c92f461f192fa8c7f0f8c31f4bbf893e48a256ec23715b92e869ab839d27e1039eace837b05b21e1c07389a08c7f18fc09a49d19fc6520a3a8c75127ee27424a0c2a727820a0a49ad43b27960e9a264d3572aba25042644209803e003449a8208891303e43b644878912121c247931089134c342449318955b0c04a2648c3918610fc1fe8aac861f1cac18786ca96fb3f842f24b7385b233d25b8c343068e0b840ec46e58dbe1b947eb4b699fe24a72351c0a101461a8a5b1c6790e7920c609788308fab417c3ea41ff99aa30bc60d81ff18a115ce2b98cc51aaa07dc6ef469b8d3604540d582c496130da41a1468d8d1a5332583c0f501e6359a2a7c54f0ee52c166b7821918812c061b58c4895f716e44848205040e57fc226802895572bec5554aff86a2360257dc55b2c512be6096834d12712b7e38f8c40958708648754a9b80f20a1a4e5d4652249242e369890a8c6f500c41987bd05ce1ad42e945138492046c07384ee844710a49dd41f9987207e466e41a9841606a46a88ddb06562b7a0d4c22303521b742898ce513963fb42b08a9a8a2706a411185130dba082c16386371b161c7c56146378352088cacb45139a123102111c1a904162da4a048223064a2b7c31b8a8f0a26389256fc2c718762c0466041a9858e333c10581a915870cac94843c78ba60f1a558c6b50e9d2a9e943928d2526514c91348db84561bc446d4a89890a583469f4a87a22a454411a90e4896f1b6425b4a69a5964c8c2fb9312949f4b342f9931488bf4c2c8df845f263d28a65f790c2895312a45414a1d89262d8a505c4a30161245e29689168ed71bacaae876b0e51268e0fb8f7293431bcc88193f0923316f482986432c7d240e0f78c8691872c1c57d8bd101e6363a39bc3290e6d227e5b98c3701e62a1a431cba120d51cc67cf8ef91bd639a460a8731201507f600d81fc90634ecc3d993970f8a1854ae1878e9013132c07c889e8fe73f8c793476d8da230f231dc8631e5918663c88255156622a43d889750d860d1ca2a849d23d24d3c31d461184aa2acc45487b120ce12744fc934f1e4d181612a88008bb3133c666415f81e624640d3815e8a8b0bac41887bb0bae14ee4048ab08a4308f4adf853a873f0d9426843598e12567a12ec4c90bb23c0426487070e06181412e855b0abe154c2ec89050d8612ac2a286bf0c2214849a789f90b523c641ac839f020a25245848ac329762bfa1acc2a528724adc12383588c2312ac15782b911f91516a1d85a88a43132438387030c0a1afc2ae855f0ab614847aa86470bd2040c4a48a8e8a43132438385d90aba156c16484e18bc20fba264c5d904ba154c2ae855f0ab616a42a284e112a612ac2dc861125562af430c88fd14160414a1d876d1e32132414785e102222a9c57d8af914d2187a264c5e9009a0f146198c4b18fa2dc426485208edb16a4a1d855f020a154c2ae8edf12c61784145876d0fe6230c4818f1d1592086459848c3989e2a24ad88c8d1ab230e23b6c04d15be140c5434619895616e40578653055618ac22788452772235a308d36f150517665df86ff0dda525a270c55d0ab613822a2c25d0aba157c2ad85a927561bbc0e28a4f0dfe1a845df863d09c30fbc164425d8aa615742af855b0b5227cc37593f1031e4d5c9f492ab177e0e742a2863d09c254f417e81c50d3a18442dc86cb1222097414585b38bc20b22270c55b0aba16a44f98bbf0abe4fc49ab839d0aa613822a2cf2b1341138637593571bd20b244f98a9726ae4aac1e2896307de178414584e10a8a329c61a920d15ee26522a2c04d18ae31046588c9716fa133c29044e19e32013463f44b78dce1b7c736446d81f217621acc359170d0f7e24a93d686ab1b3c270431780221db218ad0c5083a432212cc52d0b1107ce0048032835306a46ee40ff81fe13620d4cc671ada56e467340099a9e0b640d4854500121bd42df86ca801307ccae881a92bba15542ab83210c8a562c1058105001229f48fe903b06aa319a0f9d5d1035257743f58d4f0a8e050c2a2836505b216e4a2b911d18f227e4a358699074d06a61b28d4f2ba2503412d82d91fde0c840d4855f0ac6058c1d3946b04b207ca164cedf150509662dc856505b209649dc8209089e00fc164885d107e31e2164c26f1439096646b85b3143907ce1b28d4f0352058c1d395d10abe51ac2b2949f0ac60c8409d8c6f05b2287412c86f50b7e1b2c7d3816b03e6182446141f386ca353c63781f30c3210da12ccd4f06ca058c1d3946b0642191476141a986ca353cae88c6f281a096416c8fef0fd6)) (q (ReplayFast.packedGroup 6 0x2eac1d0809692c74eaca26811f004a02b4209847708eb11d4218474999024eac5888c810e92258c01c95ef19251d26292812919021d2459183a1012e2cd2591c74918f92c46a268935001e57ba3a4c98b2af50a6e55c83eb15c102d655c81fb162101ae05a806b20ea1d24022829a960b2c146f040a9a09e099c22c8f07005641d483b906d043202dc05440bfa0ea41dc0229089017e420a583c2b922262bcc1a14ac586ea3c6a551c0c508ea553a51ccaa3160e2ebc07b8b92910b325c4f74619a3c6049c8e244798c3e11e45624425884a2992094c52527563c647e3812915722b2437382190c32319c51c8885277631ea442d3ab0a4a04a45648fc70dce2ae410c861918ce28e478c888521dd28e61a68ac912ce0ae48898b39068628e2442c129157232049d58ac90c3224543dc8839105e3f1c10c8f190c660f147fe8b2f1646259c4428b390ebe2cca591d07509da041230ccfc7275604a45648219190229bc55c80ef01f22c6c64d86191645326e20793bb12392c8e9d5852515923c6478e89670572444c5798b3906862c8c51cc35d15c118662b0855b097504a678c8fc70c6632049d5861915d20864077852527560494114822b0046009ca268bab14723c1437e927b29d504960948125217a50ec8484ae99ad203cc5d846199e323f1c3198c810a4a4eac30c8c9b1316103c18b822915d2041478c90ef21f21bf42b08100993718cc84385230dfa38cc10c9075045653b47828baa95d308642918e328c33370478c8fc7190214949d5855b020a147471186e704321864633907512ce0ae48898ae906860d74746454583f619d41e88544992f04a45c54c958b7e181c9a6866483f32a940fc8dba954b07ec5524c93a5fe2cd2648c5231f6d323e2af84ba88474dbc9dd8422991308e410c8e3a925334dc71d89291f81321eb10812a9903157c2b18b351efa14647db4c7f85c6186c1ff4c7d97562cd263dd2bf2059304630d843095ab2b0c650496b8a062a0a315d1350842452a292c5250c564a3c9d5896b0abe156c082907892d72a3c4b589e39c762b542868e4e927b450ca45484783f655a238ec3a304f60d0a116c40f0822009c1164525a51e31f4800928f0a4a14247e34525a7564d5c383928f0c56304463f85250c86408438186bf0d86383478c871d069a0d744238e788e3b1c7443a87b52bf217a2423c34307460e94063887d0bd114963818c7d182218ac947870726ae4eac42382670416149473090130ae60b4433b90472739149638485251c963fe416886772739149638482670416189c2928fbd1caa32fc2b881f712164a7463d935d0aae3d6a423ca8f251e4eac72e8c7d182218ac38386270e061b5435f86c3251e4d5c64381fb0c46544c43a87b90f6620bc3e289e3108e40146a28fff19023aa41ae8785047a24f2640d15b0f420afc3c848479822321c383862703f618aca8987b9105e278c3118875251e4d5c423850d16be304464381fb0e0e189c315862310ea544c3dc882f13c6211c2808c7d251e1c0c38e8ff720a20d34644820b1a4a32045b44c898e0e189c60881fb13c61c0c947901d0d861e44757484798fa304438186c3251e4d5c7e58d331f8a3224423841f0aaa155c2ac8f791e8e2c545fa4c89869a0d743c88e9a990f4a3c8084c818aaa4d7263fcc7f190e3204a8b8689273132066438c7f251e4eac640835b289a25245ae4c8198fa18ac94793570aae3202643cc7f0e0e31f4642c643041932062c4841f240531fe9478c7d0c564d5c2aa8589083e13b49014c7d8ab64a3c7ca928f1f8e141c5ae4c7b8cf2355a63ac6d32a95307e1e88d27011530469478de08c574a3c3158de1182218ac9478b5d01ee3e52608c62b251e3784315928f0ac630440798b5c976f43ac10c8a8e81eb03d455c462b8c564a3c9d58a8f12d70864875873995e645841d1462b8c564eac7158c7518f918ae38186c101de4eac2aa85610ab613bc2b18c7d18f61afc361928f1c9e4d5c2c486d31c762edc4b58e1f12ca391426793471cc618ac39c80af013a37dc1b18c1f2af233da63ed3ab1add31ee9ab93ab1cd531d607b93ab15a92ffe0fd8b56954b07dc6984a5da94a29724d2c6f32bbe0decaed953d032e2a94394479b95721e6c57049558ad62ffa406c2fd06511f965478f0f17151a7632f869c8a530f540268529101a1f94a6d89a4812f2e2c4aa8125012d2e2e9389076970b181c089955c8eb70a943ad4a9d9a920ad47754a9593de0134596406596a629d40328ace94c308bc86c49f993f2298454a81ab153927e65c58d01170920063de95e48fe716e4333880113f21fca637d05d05c5319e16893a9122918a62d6862892071bfc614870690074e3440192d712061bea495c5ad29fa07ec316892a98af03e429dc1fb05da265c29d87ba97ab315c55c41fd83fa2c045ea42578ade095a62bc1fb151d2dae33a8ad8913f227c07a80f716d531467aa8a8e98970fb43234101807a262c08095a90bb63bda5ddc6bf23112ad60d78ab490131c344044731abfa1cc2584cfef161128ae8548a2a89a71afc2694b77a8fe0b8a556c00923812aae0728aac8dcb037c82a46d98db21b9231ac6351cbd25b65558dea903f06545dd471b8c9a1c6a3a3d145182906e602881b88b8b1c243a3434b8de60d2a0dfc1c1037d118e338846285f7) (ReplayFast.packedGroup 6 0x31fc30d8413289a189c5d58ab90e922e8c78640718b5212ccaca92d3215207bc08286430dfe1b0c35f834304d20a34a2784031452109c038843f08ea28e41d7835d242511d608290750432141c5d7443f8a0e2f92213c105130e10fc8424403820a2ae4570932f0f664e5c201898716262c845ad88bd167d100ea278ff3168201c45ef8bee80e313cc038428d820a2eac23a8ab915c22d045cb823682ef149496993ab215207bc2ad855f020a16540548a8f00ce0e441a6839b280a08245d58ab9096216a425984b915460da415f8ae1265e212416987b302ee1f14199823d051a0a1c10593b90c86104c2018c1d084e11d4ac8848b037112c62a9855b25a616840ce8ec70b26190c24f82e31821066e7f6851d1862066c258438f871e458454348c397fe2ae2446c22b015e538228ec8b5147210fc45c8219043d02a62ae80a88963141c6a140a980ce02a455c848d8a1a3752054c55d015111de61a8a82833707ec618850717b102a60cd8477091a02a4105448d88ee1234969819b0ac24eac0338a8f08e21fc44f18b4d25ae14043dc8b1f15325634590448d8c864a0223bc561041911c6618850d18490f8660e829714d6230a0cdc561041a14740cd81ef0aae15942b08a8f0a4a4eac1f086270dfa190c3208bb305c652dc8a1820f289a519c01b848d08ee10c4258847123d247349a5858b17560e9c0cb82b304f60d1c6038ae088e30f84320819b0aae158429286fd1766190c8a19467041e00dc23b93ab289a14742b2847088ef10aca1e447180ce16244b28f0f23a10f8628e819b03de155c2b28a8f0a4a4eac37f8c6f0d861afc376918921520ffca5b9143078a11dc1f08471289a00a47838ec3086e07741d0839b015a3c24ade921f17562b8403282d311aa2d8223ec8b914720ebc23e843f0e121fa223ac987087e47420cdc7710aae159428e85612756066ca8f858926ba4dd49a5888d125211d41064929951e019c1d3804d177e473223ac5570ac214742b2819b0b1227cc32093ab0a4a4d749ba934b2a3e2eac1cd82c10fea1da46eb89f5032e1ec4544847511c726ec53d4475a2ba11d2446d60f1e69066e0cd8c852501221615391610505066e54780670a4a4eac442819b0dd6384cb0093f11fd255741cd89670d222a24026419b951e3c3c0cd447d899e11f45ef4885951e4eac44286ed111a22e43a4862d087d2236375819b151d2216547852527561bfc313888527e255741cd8a970e922e2a442c627151e4eac3a4819b910a07ec0cd9084910b019c8fd8b3b0fe3141c2868f8e8e9322e451c888d174d18663758b888aa3127c918864126b514762b08688883f2a3c033852527560e847829371044a102c02642f38136512a0e3ca830a225472094c70d0fe101fe28e8a8280cf2a3c0948dc100ce1bb437f86411e324eac03f8b350a3a3df203fcf190ac201fc5868a0f159104a603386ed0dfe18f47e0407f9e32156c64840679f8e4eac6408067025201fc0f781c7043242a4179812516690bce7e393ab1902019c094807f03de071c10c90a910be41d20e3cd6915922ba470a8e350cea049a03fcfc7038e03bc09480672756370403f8e151c6a19d40c7c1fb024f18b4471407f8432370429293ab1902071c18b822900fe04a459a818f024e42f41d082f31251049e093909085e701fc14541c7a756149403f8129038e0e84179828b0e910bce9d58525190201fc0338129031e2cd40e3839d05e60e8420f8bf31e8a03cc8278069051634c220fcbf90c5a07ec07986230f2a3222179cbf51b7a38dc7a38fbd01e607ec82791c523ea01a41798d33145647ba0e3d3ab0a4a320403f8129166a063c0e38bf51b7a3ef407981fb0c31071e0e38dc0843f18b48a941c7a7561494640807f02522cd40c781c701e62fe20e3c619154a07ec5158e350432479409391c6831f5014a279415289a50eca8f8023001e00949f8822921e626ec5de8b9d17622fd45f98bfb043207ec1ae928a825304a432186ff0d7e17946408129124a0414033807f031e2cd46e08bf91e9603cc82780691a6d063e59a8525275642a46408129124a0414321818f074250ec535418f8252190c37f86bf0bc60f641e28207124a019c48c8525275642a43608c81020a289c5d59405289e047ca8f89351ed202ac04c80ad10fa104c350915f0fe615444c49075031e36f47bc8fa91c223a6a0c7d1d704325872033c12900ce02a63218bbb0dfd019e64093ab043e217c8a1944d18fa14949d5821f2286513410585570252320442f856105c601fc03383a1050e077410783e10aba12349b88f05038e3c3c3828dd9031e41bc054841f21091d266b48dbd19ba38746dd421fa756149403f8c81110a155c14583a107361d24a279415155615844dd8345173a2ec45fa8bf317be087c3f44885a75601fc0338885185e2c6a442d3ab00fe019c59a8749282a50ec4424749a75601fc58d8067857242a48b08a2b00ce34da03fc12919024eac5988749057208a4854822b22c2004404d828300fd2cc632186ff168a1afc8c485e504d251ccaa7474999024eac3a4885f22860b8c5f38037041e51340ef81e116620a3c63e4b318a4a4eaca2685610aae136c59a8a6b12c71bf4365474982521d244b18b1b8ac2320429293ab020a2c8c55c8ac914de2cc45978b1b043207ec07c91ee9647))) (q (q (ReplayFast.packedGroup 6 0x103c0bbc4bb05910446088806727565054547855500e204044f481fb01de008405487bf0a1a393c7ab84f482574b4c092c5111505044629283171316019c9d5941500422a3c1d08f0526e2107c11292d308260132080c021091a019a06bc4ed27561494054811102ee0e84547812b07ca57bc033806b0aaa01c4080892500420e6c0928b23157206144dd812d16760f140cd8815036606243dc882f01ae2cf47fe8b3e8367008403393ab2c22393a0cdcab9271a20b40c48acf1ffa2b420c4cab929fa2d5a0c2ca7514fe29c453b8a650e12133c3f44125a89e50545558345137605ec89681250f5d05ee5fe857112a90496842850d176a0492095c10127561494054811102ee01c40358555277613b40bd868725021bf4095417b80422a3c033852527562c8c59d8a83038e14245a483fd04324b0a080d3ab0a4a02a4088817700e201ac2aa8021151e1bb496986ff097604ac0808b2316762cdc8a54177a2c24cf48e492d3109d0446038852500d6155401080a9275605dc08882a7022605ec37e818523924b4c25d8101109e089404d8f0506c62eac1428c3108ed06169d5852500ce044c01080a929d608ac5798b0709d6026c0558f05170e05245d5836315c226ec212417b804214949d586ff2be21bb491c8cdb0455044e44686ed0c1e1bfa088c17700e201ac2aa8021151e019c9d5811302224bfc59d90e082ef4eac49a4113830650ec9b881b3009904462928a8f03061bf4035802100ce4eac4f781111baa07ec089812b009a4bfc9dd91c9168d04ae438941515561a1c2ed86ca822724947fd41118a1214342cc859d15722a0c0fd92d3124a10b45a98acf04324b2205fc5990a5501c60358a8f00ce14949d589f30dd64fc4aae96011c260e6c54b804d177e181c544406b804202a49d5855526ba1624aad86ff00e201ac4b3860f11b64b4c62384e7097a3b7a038c0210aaa4d7437f86270a4a4dd49a5955b0b124eaca8f80a903de02fc1cd87f51bae1da4643819714764dcc43e83470222217c1718bab005a2ae4570953100e22b741e28a9e82231bfc8e485e1040a081c4fa899b131654da05fc5250152553c0f7934b2756547c4ae83a704120d341ef91cd1e46127c5d58ab915c20b4c99787b30f8a0ccc11e82870416289c2d9406b8a4a00842aa9375269616249ae93ab2a3e01ac4ae812b125101ae29280210aaa4dd49a593ab0736321c05f80270026262c035899a817f00842aa935d0a4a4dd42c4839b0ed24dcc05487f51476375caad802d017e0c5c50084ed00e2472462a8860817f00b401085550b1214941cd80a90fea28ec6eb9375269601ac27786c50bd201c62188dfa80d7008429293750b120e6c3fa81972756547c0548a8f06c62c8c471402d8aa2044a010c55b0abe008405493ab005a047ca1d951f013202b425f85a8805b4eac0338a8f0152008401691c900d62a0c288806680d72ae45418503158e2c2c5078b1e805b041401080a9151e019c9d5802d0af2104411693bb081e4afc04e8013010201ac0388ab9150640b410c8dd308f101c60828511022100b60108067005a01ae03585110a0e3c2a035ca830a062c82016c02101522a3c03393ab00d602fc541802d07fa58fc0388229043243c205fc06b020a169c5d5402d804202a4547806727562a0c038821921de00b411540718a062b1a035c02101522a3c03393ab00d60b24082963f06c608a4061804d09c20f82035c525020a00840548a8f00ce4eac03593832c7e08a40388a8308460ff478e84e107aa2a141d089bb02ee16a2038c52501522a3c5d58b2307421384535406b80420b22017c369068900862ad92d3015200bc3758a27004209a417194b70c364fc49f49549158a10c2010c02f275614943758e1325a6259c2ad855f020a154c5478b2300d655245df8021004a2e04b008f8106d6168c2c280b1074e076406188e280d714940178a2701522a3c03393ab0dd6384c2ad855f020a4b4c4b3804d0736321c9f88dd70b0a48240cd402f8ab6157c082855325a602a454793ab00e202fc017951f0b4251f45d58ec70c4e190c03589e508620d6c4718177832e0762035cab928fa04145e39231093e4fe400982fb01021d2430f80b520e500be05f80710aa6156c2af92d30b2a02a454780670a4a4eac2d484b3097200bc1cd940515e6013450e8182805f04140548a8f27560e441d39161269e00bc50e841306c20e3c01280131e1e5134040907b210a2eac8278717053a05ec24788af037100be1d3934f275645840548067005e109c940843502ee0d6ca26402f874e4d3c9d5852522c2041437e842d1e1e0e9c05480670a4a4eac83d9085031205dca278aab023e2c444dd89db05ea413c82c8267005e41c4035848b090d05de2798a66817f01c42a9855b0abe4b4c29293ab0b4e02fc1149113111a079c4888963086d02fe29293ab00ce50ec1d08105151e060c5918b8b0c8611f455c40718a4a156c2af81050aa64b4c0548a8f275642a41348071073a0e840e185a7017e3c3c14b40bfa152041420a86fd0c862ecc1719143296e186c014944d147e00dc34c8431030a41642428f0f0c3e02fa038c067015209a454793ab02ee01c41d342698ab64b4c2d08ec70c860b8c30d8551086101c62a9845d0106156c2af810525a616a4259887d269e565403882e32286) (ReplayFast.packedGroup 6 0x8c365858b00a2015c02a9199015e128c24f8d1d01f6290a044c5650ab2000404780890dd658ccb1a89db04aa05ec19e8f9a8113023c04485590002014402a8113040623fc1348f9b233a207c15d845313b644bc3778de685770004028904f00aa124448d919b2306166c2b18f8f114203dc6ea4269867e09540b9891b08a5080e0008559011e044c9a680510112413c0bd83c108aa114c2b183bf093a246c1b0959d02e6080c1a086d70dda290c15c828f1676390c07b8dc68407014402a919f233a1c5c8ca417b939a006c55988cb0f4d044e029805100aa1a043ff825522dd023e00080510ab2015c02a919920b20cfc12a813923561fd4047891b230e158c1b0811318d646e2089c05300ae014402a87172376125c8db859b136a280c18b8a1a811f0004028805720b201548cc833f235604e412a855902250226044808e8227014402b8055233251842c791bb04d246e2047c001011d03ee07d8227231d023e02b805120c902262ac8001011258cc04783c108aa0efcace855905f6296a047c9cd0036112401d817a8113114c4e6811300360c7203eca2d06a23aa2002c98f13fe0d444bb40018ab2000403e80050ac6014c02a808f011226c44bd91391275022602980570e1a022430a408f80a601544d58973227224ca044c6cf10320224ae589308113206c3e688190d9e48acae58970800b00040298057000a25fc503893f24561f2c2b188190c2a273a002c00106be05a403e805300ae158c48c8005011209fc46b907d0c864b9c85b4089923200142dc805300aa047499f846b269a178c92e926324be190c20b8a82800b1bac029805700aa58d41d5926080030d7c0b4807500f201f41338089000a0004047804f00a6015c02a95df06fe1564b1a926104fe09f41c7925129e249942e582b924aa08bc101878905750e3e027816906be156403c807506fe01f4029805700aa40f41c78a070d4e28ca1c7c04f00f201d41bf807d0ac60e3a1bfd14904aa0b841a3837f14290e3e367805300ae015481e9635207e1f0ca37939713a618545044361a3ee014c02b8a131382277c3688615272e1f0c338867514a2006c51e435f82d2156402980571442266452d8a0d066a40bc2b788171032210443c925312d20b6449c834922920d3413f8281214e53c4521433580a6015c02a899914b6261450690a3246d0cce3d48908862f19c435342fb9332014c50689691a5a27da17ac7cd0e750b262a99634851f46448de85f723650a36a81951b071109a638b8a5a81eb014c028886d01ea0572116d5830c29089630a881110d907863e4922a83bf014c02b86151c1627120e3c501119106e600b8a56836718247b541a79322066e2a989928143017402f80a1014605fa0c8cf011505007e4d490c8801b003400f4189986a3c74117899507a9061610c8e4e82af511c1454113804e055a00fc01f2bfa044a0abc5c702ad05ee10781e102af094c0804151a7a20dec394412b85ce25b2089c20f0ee1044602f835e8203199c6d9866a81af003c2aa8563028d033e6ea8ab914c6069c5ca40c98dba3542054cc7716fe06ac65e4071807e10c2035c5652605019e0c88a0a80cb36fc8048fd680432d743168b56802f005c032802100ce2d342808b2480cb019c01087f1002f158c0388525002e00fc03286fd0bc2083c0ef81e109ce1b2a032c071002e01ac2aa802101522a3c03393ab0dfe27cc37690a909da03248a1944d00ca2ae40c280cf27f20274056937106c6051c4dd40cfa75614940338a8f0dfe1bb48549143289a019455c89f3030a008459d803f041e077417180a907e61afc3618437168a47442338f070cd60e841cd80cf21960d0c4c3815102ae052c47c8ad08193005c49286ff0dda008449180b588462a0a032ca8f0a4a2eac1d08a6a802f01c400b86ff13661afc2f1885e802f01c429286fd002e17740328ef728b5019629286fd002e01c42ee80a900424eac03280c9109a02d48e4806b0aaa13bc4388bab1e0a4dc45d0844f18f21a846d48b4f229d005e9d5806701520084038806501922134035855510be13bc34386c917564dc45d0828f271204042278a5f002e2d3c8e88d8d01e62f3a064c84d25a6249442f9143289a2eac9b8841310550196292884d00e207bc01080a900d61554547806727562ae406b92d3124a28fc1ff90a910be450c31386fd09de5134a9886c502222cec0c281130cca3fcc06484310826027405693712a9e13542e98064819313bc57e842b02561304064809909aa26ea095d1d109de02b49b884d51371044e36284ab090a173c4cf4111815254c455c960115c22b74169874f0b5a2d7206bc84d00e201ac01080a9150602d442f89b301ae55742068aca82034dc49c48aee81af2a0c035855500422cec3158021015212ea05ad1c9022501c60358555004202a45478067275601c406b8101167604444c590e1016a47240c44113881e2b2a05acab903f62cec05a84cf167904462aa8b3b09de131c36285e921c202d655c86d3186202d40fd8acf168e29d459e8b59066a2b849a38dad16a9040606b80710a4a01ac2aa802101522a3c03393ab022213bc36288710bd204045918bab054e044c1d08f0526e22114115847114924b4ca7a88b501e605ec95392a5231a0eb4951411180ce262c06b8021015204ac0888189924a)) (q (ReplayFast.packedGroup 6 0x295c019805700aa013c0ae865b0502472452141618c2a27620aec05300ae282429e89f0809f0a0440d87cd1496295c0dc805700aa196c0278a430dda4b4c31e85b70aba156c1da959d1dc9044e04781b90066014c02b80510226284c4ce81ab02b6133c4ff411380a6015c00287670eea4e5c817807d941a00ce01985531baa15540b08932806706e4029805102c601f40198555131a21b407c8ee88067058c0898a57006601f40dc805300ae1d9c0d587790efa4e343ee92d707320e5c0f782b3069a4fc414585410a7e4b3c926411380fa058c029805102ca1eec3be811302b905960898914806701f40b1803302ca154c516416580a2057c458407d8066296c03e8a570002154c37581651d52257caef95db06f60b642dd953d0286152c57d824d02a2268430989f482cb155403e816512e614044bb416582ca2544280895682c715540b14165abbe1504a9e41638002154c0a6c8d1038e231203ec08f0aaa01f2089c5531baa03cc450407d8226014c02885531baa01f47c7411382261d9c3ba87c5245605320b0c501126d053649b850d1571044e29680010372014c0d388bf125a48ac3e5877d1882223a019c1b90066266203ec7d3245500ce03e80330e12014c02a808f0ece1dd43bf87c5246e155c4de80ff130a1cc451b40ff8d9e3d82047c00111b901f60dc819b00661c2403e85570e62154c4da8a170cea1b3c02b805110961fdc23283d10aaa3e3a03ec98506a2251400088dd11de22aa027c05300aa261491b8998806700142ab8a4b0066154c510403380021c2401988dd00ae01543b3877b0efe210403e40338ce226f2002c1b91331000652b81b90abe15645068565000a000402980570e1a158c04786d3009e243c4a6803312a1023e386805300ae243449889330cf208b2027c0010aca158c386804f122626ac33c890b11e1013e36985650e1a014c02b8615102a20649c688691242576433c88ec806719e4a8440058ab2000400280330dde0b640478563009e03fc3ab811281ff023c002814d067e2664000805700a205848d580ff02c6461a07fc05700a203fa0b0c169029b014c02b90b7009e001416c86ef0eae158c2ac80010066023c089c66309b65672027c04f000a0b643778559000204ec02980570aca044c4ed90b6822704ec007809d123621cc0b940c18dde1342027c001000a023c2ac804f1332015c02880c120b20cfc0b091ab230e03fe1c982c723410306029805702ca42da027c001000a00cc047825b05b21bbc2ac804f0eae198cace8ef701fe136a047c00505b20d24028805502d2416a044c0f71f1d01f632c86a50e250016002805300aa01f452d8999130a0cdc37089f680fb00145108a5b0ae227da002c0010dd6001403e80892aba023c3308212811f014c02a90ae811301f4002800100a601540448f9b011e044c92380c120522602089c05500a6496c0298055058e495c1c98998811f00140ce963312b10226b1986eb042619843b4819d101e1f8203ec0050dd6000403e82130cc255743b489dd0fc101f600281690a9a58cc375805100aa4fc4aae93e9032a0e14472919305fa1b2c32e855906a50016000800502d201f400086eb00a6015c02a926104260aa4130805700a60154930800100fa47fc0ee925103d61e8c92a86eb04260014392926f02de19fc9269265045e166447d407d80020014375805300ae01543b4807d24c249ac3d182131ef6492c92a81dd02de19fc928924d24ca08bc1c988e880fb00040b480058dd6015c028805523324164109800527e21da446f924b23d90016375805100ae01548cc821320b247fc3f081e913ba46e487191a517121f8c8d882c722ce13fc8d08af711ed000602b805100aa00042ac8089011e01f48cc9059000a4fc4aae93e91f7e207c01180eb115a0992002c17b000201f482c805100ae01548cc8089000a46ac7c188e6800b015c03e8051000200148dd85590112023c08991b8800b0004028805700fa022482c8b27235615640a69167011e46e427b800482f71564044800100fa4164047805700a201548cc80af015a0e240118265129e014402b80af20b205348b391b92a3246ac0bd84a1062e46c20bdc05700a246e408991ba80fb023c04485590002014403e80af015a58cc24e8499071605ec15d814d051a51a447286630d961bbc376820314860ae4134828e80fb023c0448559000201f47cd817b05f61bac2b293f1103e276a17dcf9b00a201545939195066a167ca1882fa866b01540288f9b029a458c8ce934d21ee0c5e27f800485f70e240128ebe82f700047cd808f011255740bd9435050d05ee028800100aa467c047955d233a02242ac8113232901f604780890ab2000402892492aba01f437786ed070e290c5e382b905760a3c0a6817a8577023caae80890ab20004029805122f645f4089917280fb02242ac92490aca01f20bdc269040501f6047955d01121564000934d089e276c012817b029a3efc101833500fa264a134c00500a2044c8da84ff22d1080e02891ad2352459427f89e713fe15bc4f0417b811e557404485590002014c028917b22fa044c8b9906322e1044e38b8005145a15ac509408f81121564000805300a201540478197033a41648b792490ed21622047c559011200046e2808e81f70bf43b4408fa6ba41641c4946911be) (q (ReplayFast.packedGroup 6 0x50b2116cf5305310896375955d09922914b0380c5225d084e1228633203d080e2d88b2a83e70f741b641ed89ae0a420f5c1eb10a507860f08aac83d708140f641e99a9e03ac0ec81bd23f1078616c800906ca247a0efc30914450006000894682f300040bc41c7800212ba0ddc0010e6506e673d8ea8834f2e345b2419b81ee188a053c0a7044d0636abf90be81170f440fd86750a8a1ae435d85d72a1a022a0c2c7c5272e04bc290878e830342a4442417b949a0f34355416f85ea1e120b6c017064505a600b8d4682c7058c5a185071f5905963888ab082c7156c7c5408f86d6023c448861082c3002c0f987ea82bf0b5c594415d883a2a0a0a8c4191505053625582bf056218145fb41138bca19cc324410f8c8a19242f0843081eb1b4c37886eb203e1bcc36a86bf0d861b045478e691fa6086416880f5064a2b0c57982a711b62af411483430cce02ac057872d0046009c8e78eb7204a0514090841305ee499c96a85b1246a4b943e084fd066103d637586f31cd21bc480f8a8f04321b5407a834d12de319a080cedf08622a0a07ac6f30dd60ca4031c0630de21bcc39c90eb0aa61bac379855501ea55c473440f58dd61bc454782190183297480f406380c61bc437987390dd6297480f811301822d9456185070ab63262060c55b15ad018e37886f30e72018c7278bb72001018e0a686f30de21ce403183a507461bcc37886eb21d60304087943b02a21bac37886bf02ba192407a827b0bc215a4396932b0de21afc2b08563109a04049b88be082bb178c89d83e307ba1584207815b897606420a8d58b0c8a48ec2858e34829b018c1d185690e5a0a949ea40c1a03e2e3c61b856b0225018e37886f30e7243ac3758151186e056c0318c990a322a42031c6eb02a2056c62186f318b20e941d186f10e72018c61586d5033e03040a690eb171e0574aaa8cc3099e031c2b085632c0602145bf91a7112a04bc3828721093604b4634911d0b6905763758c430de63164267870d0d7e1ecc9f385b11efe332a0adc6f10de61bac39c90eb02a230dc1d283a300c61b54060814d043235c467c81f702ba056c105929d0e0a1c8417c926c82bb1404716415b8dd6054437983a507461bc439c806319f21b540cf80c121d62e3c26780c70ac238842b18bb9010a01a48d388950e0a1c8424d812d025e44742da8df882a30e941d186f10de61ce403186d50dd6030428583a507461bc4379873900c61b5437580c1029a2a3c0c290ea829b1bc4375901f0a164002060c73902a2030480f8ca31a6636f471b8fb3021e07dc28b8fbd19be3de45e8840881831c3487581130d9a043c060814d193e308c61c8c4f0a2e3234401856116c6320a0a6c70d043218c46788e331ad207dc28b8e2315c61584a8741139c7a2b0c65440c195aa38d2031c6f30de2018c0878113029a03047de414d8de23f1c87586eb0de61bc436a86bf0d86053431386490df603d442a81ef0e3a1ed40ad8d69043230e20add32f1be62b0c63041519f5238c45618c9c82271bcc031810f0de2142c08980c11ff1044e031850b1baa1bac37886d50d7e1b0c089814d2001044e313864901ea07bc38e89b71d5103d6a61821c80c71bac3798063037605b45b2811f1291018e37586f1203e030416080c70de6018c07a811304f64dc46ec94510e0a3c4497492d924d20cbc6fc414da1d61bc435f85e302a20be43ea87210299054638293f9029b4bdc2f992ee81831bac378958b0c8a030497b82f90e09044e37586f10d7e17a42f2864907c6530c2b340f58d8656bc1a240c18dd61bc4ac5864525ee1c843ea4063ac42018a005d36b230a0dc444193a50de6503400482d91a76002c04a84c4811f0dac172825523e62acc03a8347032e1d9203ec62d2a85015e3af8837107220f443b95f680ab1c2444b4053852609b2028cc5f03de0b9c1678561009f1cc4518400584aa07f43f9400194ba06e44cc800500022482002c005128a07dc5474005928a0014019c2b5151d0016047805100aa09cc3d2938d05da03cc45540018002015c0198005009e01f402988cd11a222cc46486d30ad6382c267881510364e343e6922b117626942b088b711824b5c9a381ef1b5a2362029c005009e00cc0dc80510182014c50189910ece1dd43e2922b12f626944ad815f1135014e0dc8999000a013c52b8a2100a6015c3b381ab0eea1df49cb87dd10ae14e2060c05300ae014449d892d1baa24dc0d584cf02b501f60278033000206e4029805700a201f449d892d1166375449984cb0356056a03ec07d009e001401981b901ea269408980f9018207844bd40f580fa013c01981b901ea044e4e48f8f131a077c408876681eb014c028886d01821de44ad938d29590306029805700a2089203ec04f00020532027c55b00a6015c02787790eea4e349cb87c502c2295c00286eb00660004466893b139248ac07c897b122a256c7c08e412bbe576c1bd85bb2a7a0b641a5808d02a203040c68180809f000446e80f513b10016002800111c206e44ce80331426014c02b805113fe133c0ad81a5116100160898a21000a013c047807d02ba058c2ad89c482c701f4029805700a2185440d877f10da25120aec05300ae133c0288055030e1fe46b5815b069a19ec0d28ab315c1013e0198a0d009e210c40c805300ae18542ad89d8809f) (ReplayFast.packedGroup 6 0x158410e93030ab6158c35a40d9ab463c92066c2d90199030e80a80c31f31033610282512c2e503434f40c3857624942ad8fcd15061424803409782620b640f59456809b180c30686ca8097306c00b864a800f05a402689f3000e088c1d884291709001e4f9804d26d61bac003855b0236006400780250bb615741fb40078096005c04b82c727e201349b580070b2a2a3c2af80d90aba156c2d0827104ee04144f986f9019a030c0c4837081b3025c2d193f081871da46eb86090231025e54793570096005c4f980c3058e01343218415012e557437582fd076e0c0ca0280070aa61be42ca855d0206555c2af803d06e1030e9ab8303280a001c00b804b15060b1c54781470311025e025801726ae0c0ca0280070e4a025c12e8147151d025e392804b002e0134375935705fa0edc18189f3280a0d3400386270aa6058c38686f90b2a1054321842d0aba0b1c7f685a90ab6157c85a819f06aa4e641b883872762133c061404da6ae005c19189f30dd6013404b80fb1201025e0268a8f0096005c163935706464dac00389f30aa6058c375864325a61864aa482dd05b60bfc55582fd05b251a4009855b26f2582c04b8c3115722b845a890ab164a075c553404d951e012c00b82c726ae0c8c9b5800713e6189c2a981630dd61be42ca810101b22a0c32192d3096a12e42598119031a386c34985a70db60b2497f804d02aa14a20c6ca83096612e425a936b0aa6058c38685951e36228c94b804d0a523f1c4d786a913d503ee546860701f6297a0a3c2c7009a2bdc59a85a7031904664328221113103669ab8017064627cc20a837303be0c0c17f83850c8e235ca6040c39dae0e2c1628c73183e31b2003c9f30096082c2f0800707120402003c0c3009627cc9ab820b144e2a0c00b82c70bc247249dc856d0aa61bac0038a050ab616842ae85a70abe1caca998147173e4f744dd80c521de0c1454780d9056a2f3206cca93170503165d58b50818727cc025820b0bc2289c8e480371c7204042ae93588097005c9ab811900960164062404b8232012c2d0955c809704642d08119092e4d5c00b86eb0e562b4c02584b90705012e08c89f326ae1bac39580d90186012c1719143050e191c871833b24f62072025c37f0aba04644f993570dd61cac06c82870abe154c02580170186156c8e48a270bba2a0ca99857b137608941828bab14da140c537437f8b4e04661bf80c313e60e24171802d023255721c5c89f0a650e268e48a271c710dfe08080c3007e27cc2f082e302050de639f907e820715742ad83f681870dfc1c480c30196031c04e80990dd627cc2af855d0ab60a24081864325a60de4aa4843106b64e641c543798ab60094557838a820715740818e3926aa0de2081ca830ab6157476f938302060e2e0ec811b13762eac53d438986fe1d6c00b82ca86ff0dfc145438799422dd46418c8d18ea30e21c2c6eb0ed217fc304918a86ff15742af855b05060dfc08294a90fc9031637580c50b421cacaae849707074f8c191437fa5a62a348e483ef11ea0de69698a83151a27cc2a986eb1dbe181c64a86010c1e1da4858833b0d9505565868b2f02aa2cca0ddc1bb0fcd0dce87783d515ce10645304371809a14a404b8b8b21fa29ba12ec25d2ab905e62db863d29e2294c8298b7d01a205e4958895286c3154c0b1435f839249f21acd275248614c4939435384160b1c4f4818d022a1434581434b99d612aa1a0c1310ca209546198f2127f9013e16c804e867f1c3419b433d8aae058a19bc55902c506762aa8162829b57f40a6819d278621fc05842a987ba0fb47ba40d58e121b4c06a416382c60aa219ac52315050b360fb82b50da60b349a440ff8cea1c249da880101fd0cc61e78a82865f190c0494243834a4ec457c824281ab035400043178a122a0a154cb431fbe14347d6425b8b8e008c12d82df0552241ca9a42fb9f1e52446ea42f988422a0a08cc4a102310bde06383bc85d3405433e901a849f093c7f1828681a70d5c16882e901a61eca0bcc3dd18b90006413871310ea0002091c0a10036001206ac6cf0e261ef441388750f821b7c2d685a52a2224541ab86e324a64ec41ac80d50d0a1a0c09184fb02f10bd63cb8ada80f32da4950407580ea01e432882d927c245248ad813b09010b9678b8dd485af0d944a042b185623e6215dca5d20490ac680385011f990aa616f8620854f016403a807906fe04ec09c8a14853307f4027406794ba019c375896d0abe03d214bc06312b9070635f86c303810a4e031961483831e4439187a0837f1fa4388892a80cf1bac89d406386d658840df85530382070c03196010e523e040334063837e005c1b5800b00c50a4616c857e837f005c1b581bf1106018cb0041bfaa8206fc6a785410d6506fe00b836b052206fc394806380c61fb2148c36b2a821cda147cb37223d0a364b68eb7255a3052132d01f0b9a12ec324826514d10a0614b8a8e80c70e8403142738e56128c394426d8a323fea134ca8d06e60dac5239621012a586a116c22d2579099652785f10bde4b02130c363051505f6379838329ca1caa054c17d0151072e98794171bb2072c4fe8379068905f680f8c37043238140d58bb8817757f43514001aa22494c247835705a21f7c3de8745072a0e5c96b9385017605f40004015802a08e2122d5d9283a))))) (q (q (q (ReplayFast.packedGroup 6 0x16141bd8b0106ce40e21bdc569090d059e0c7855b00ce414c2ae855f0af62abc36385b906f616840b39549080e4dfc2ef809086f7063c2af855b00ce15ec2dc85ab06c21c344b68fa520a6157428888832c020dec04881ef05d61ecc20b86350d790a060c790530aba157c291907d287e048c3f994930501149690a92190a62477a140c55b0abe144408282808a4715742af8511083212ac2ad8361243a0aec5578447263e148621e83ae831f15740668431151e0304288818f12d9147e04580da8a3b06143d9451794820e3a243c3a306fe4e041fb43cb890e0f2a28ac0b106cf0d9ca808b7084d3019c134895d06d6023c16089f48a23157c00b841c8a1f4fc46eb89f5015611ea285cbf3178230046078c21179114262b183a288af4e5c1c6c3951c160fda116c0cd03f625b2049c0930182125404983e32b15024e2ad850301260bbc2c686270ac228ec79789f3002e233c1c6845720223bb480d8357045608b222bc0170c4e27cc1778a3b1e5e0e341778a8f0f1608ac316845720420d5c778450387c63b4a049c0930ab6125454783e30c5a008427fcfc10a1a3fea049ce5d0c4e024a27ec0171205125627e8a8e8813124497c438b892a11ea1c4c409071215ac1c544158fa24be2200c415080113f63198a8289f718e454143fd87fa2a0a26dc52d0acd115629684da88a714b422944478a5a11520a4c52d0291052e296814a82c7111c0b1444b8896058a0a0c14102c513de2a48162889b11340b144e18a8e058a268c54302c513262be8162898b16040b144c18b0e058a25fc53f02c5050e0a18162827b04f40b144bd8dc2214225ac5e117a5017602e92ae85d316ec17444b180123572257c641170902fe0cf80be852b16e414a41f5912207d2005c00b0c5d0a66afe829880eb016403a44a385561a720dac1b50d1911f6134847c87bb001c55b41ed87ba07b204ac09d012901062b0804089331344497448f8da21a3a246c71528d9121e2e589be88fb11f488741fdabfa07f2242c5b70dea099223ec68b0de2468a23cd0d115f255321e6c3cd150511de3628574885f2dec61f8a8b196e31346324407885e101c541446d9baa3aa408a8236861f069c3b0830e88d71b9c40444678c5a1d421bdc2d305a20dea1dcd54f1b5903c633d80f086e70b841dc437186e60e3c235837108ce0e1433a846c88eb297460440a994ba02a2146ca5d051903d652e80f4834f29740d3447194ba2d92032ca5d00c911ae52e874088cf29742fe446594ba52d222eca5d1eb1113e52e85cc889329747cb443f94ba170a21aca5d1f2110c652e8e72884f297475d442594ba333a211ca5d0e8d108652e9068883f297453e441d94ba25ba20cca5d1b4d105e52e8d4a87e329741f8440d94ba57d2204ca5d2b6d100e52e95aa87ff297452c43f794ba3f4a1f0ca5d1f710f7e52e8dc287b7297477c43cf94ba3d021e0ca5d1c410efe52e8d18877b29746d143b594ba3d321d7ca5d1ed90eb652e8bda8747297460a439d94ba32f21cdca5d19a50e5652e900a87272974728439194ba40aa1c7ca5d1ee10e2e52e8fd687132974807438794ba39b21c2ca5d1f450e0e52e8e8a86ff297475b437b94ba37e21b9ca5d1bdd0dc652e8c1886bf2974645435d94ba34e21aaca5d19310d2e52e8bea865f1574195ca5d26050c56194829285d30dec479936b0aa60b6437983451f022dcc3b9861713e901ae52e806a8593297473442a794ba357a13bc3db06d909d6174901084cb0b64365425d8abe3e3a112c2191cd508867b18e871a2636744d18ec8843b355c15a8ef084273aac1ae8e5883d71b2c8ad89091f4e242412a8ef283bf1bdc3e841b1a02e35547568eef04ea377a0c6d12f2ad619420c4c28313a20a220c1d459064d05e616a86bc82d3095412d9158826f4cc409b41558d8a147a078c4cf1fee35ac43a812d102603c4560414785b215648a4807502c604b489787fb0fb21f5c40993312a4614da09dc7090ade219c3e186ad0a29046609d8255066624243348a9b0b7e4df2081c6d30f8503ee15389cc81bb0decaef86f30c4a1da49f889a50a960a42061c0c300923e4c06e8a830ab63fec2918b5681bb037496990190ab63c4a06ec5611ebe404406686251bb6406c36989430339033652e90188093030c066832f0092036a066c0c300922a0c3b180dd01f63e5406680070aba154c7d08f3f1286058a07dc13114ba3e7c2ae817881bb030c02481b11f1d036e52e8f9e819b3e7c2878f7c8093012406d855b0aaa0b6404b80cd10ba037454182d9012e033442e813110a616244b280fb0dde56742b089fb0bbe12ec4d640fb92ca16242558a83151e192410987ef264a261c2048da681b70b6404b80cd10ba24942ad80db0aaa03742c489650ac60cac431835e81bb1bcc1bd856316e5036e2ad89250ac20b6404b80cd00922174a068d4f047a04b406d802510d615540b1896514ba3db46d3950a81b7353c1f18131012e03341038c2d01ba266a024c097009250341b294a901b60f8c2f486bf1015036e04b940d2952156c190836503e6103c42d8649241e229c06d834b04c901260988097019a214c16c8a8f10ba012407d832b1ea903ee16c86ef124a567454189fb0306176c1b9404981b209340f9809700921e2c554841301f6249454185630ab6218c18a40fb8566) (ReplayFast.packedGroup 6 0x4f411e85650ac654f42b4866f01d101ae2b2855f012202ec1b5834d0166006c0788337019a0ebc1ed83950e161b3c337806b0b324ec2078c01b019a02cc2d7866f12da1b3c0ce83f70e16133c078843d0e7a0294666856b072503c61e086e90b4902ee0488315017503a638095a7079d02ee2b280bb016625b400d8337019a08f406ac5af0cde1c2c367873d28de10f41e085d9076902ee00d80cd016616bc3378091068e0d0c096813d0d8602ec2cf872b0e5215a433d8d050e02158c1e740bb8122157c1a186c3068e04f409c837301760c94a1189c3034d02ee05782a508f61cba059c09100360aec44880fb0b76562c32294b7011e0c9489140918abe0242058c0d512d9024619b83910e12006c06686cf01221594058825522920d1c363834d0f420e54218867b04ad02c600d80cd057616bc2b2843f01220e443678395075e10f405882c905b256b41a440b1875e10f400d80cd0b5e1b3c05986bb059e20941a28819069a21e494c4091872a0e4400d80cd0d9e02444b680b1057616bc2b282bb05920b44059c3af087a12f41fb40b192da0e4409687090036159421880b3156619ec05840b3803615942188391025a0334367834d0275024600d80cd012a02441c887090d9e5732048c095025a0e44817809108760aec004811881633b640814091887a40bca9483e08037006c19b406ba90e036a00dc01b057602544b6806b0abe024204ac565075d024621e870b25c20e3202eca7716925534578405ba72e4cc42df839507ee0e3421d86651a6a19ec7fb839080af0e5444894cd01e20e42017c70d0d9e10f49a1838c803b5544220814a8007063c2af855d086e042c1b0801d00ae2bf400195fd0b7216841278f1b03be023c0914003831e015c4b686d30abe00742ae8afd040e081421b84b9094a0d84085851105760cbc02d81670ab6000c06d886f099600bc2d0805d05021afc2f183c509ca201c40287f708c6145a02ec10b003a10dc25c805b02ce000c0c78057040a081c437805d0abe157457e802f06c203042ad80db09960aec2d88453065e25b4369870d0a2216841408367083204141ba8407242e02ac0598195087a528418f91d3240e0bc41e0405d831e0d842ae855f0a221b0c07480df0b4247a41b38406805f02c4170802e80b7042c0c783610aba114c2af801d00ae2bf41038437097214442f0842b0ab6169c2d0805d005e1b0c37283c300b6580405d8406805f3fbc584802f04f647e202ec01d0b42156c1b0810b0abe04141b74057886e007425c818f06c2042c2ae855f0ee2156c2d385a1012a0aec197913d083201742f585bd0bd2189c36386bf082e015c048836e80af03041b4802f074a04b41cf820307820d7c02b838e80bb02543b883e7085a0f641b1955f20a60a2ca3d852f00ba482409f90f2812b41f421688d6803b063c1b0810b086e15742af810f0ab600740848283047a06dc1b3809511ae44741ec92f8812b063c1b0855d0abe144419780c1057616c438683670832025432a83cf10824f3a084c01d021e1dc42ad83610216157c2ae8511241204245f08961012a0eba084c18f021e00741b0810b0b72235c0ef858504e231e204ac2bb08a6106421e9217012200440118108803b063c08787710ab6042c2ae855f0182317c1b082bb065e114c2d880b104d20d9c20c801d05860254141834d06ca0b5c11e83af096e195421e8841258e437443b871b07350076085818f021e1dc4058855d0abe0da428a801d029a557c22080110d8e044a0a6c18f021e1dc408580b10a2a02ac1b4801d074e0e9462f825102261b1c469819302aa0ca2058c1c3037a0da4058824d16e1043e085818f0aba157c28881b706ce156c082810f02461064902832924f250346a781c3049a3762087c1b7031e25b4085855d0abe14441bd85a905d6043c0a68329098a0ce21bdc55f0ab6041408581c3037a4d2c1ba836085d706dc2d482c9021f14440c7896d03de0bb4085855d05d6043c1b042eb8abe15741b3820701421fcc23b911d06c2524c97c83a9074e009418382fd114905360f782ef05a20bac08787f3029a524c1d3410f88320aec06087b91082043a0dbc18f0ab6019c1b0896d0216157c2ae851118b60dec140410b8aba157c0db837d0a22156c2af8105021610642559088836f030408582bb0b620cbc2ad855d0ad2160c2648417083206dc1c783cf091e0ed21bec883062a0a02087c743075d042e21b84b3013a063c2ae855f0a22156c2dc837d021e17a41f383630b520a2c1d0810b20f10df62c1849b06f9043e0c785b9014610dc259810e814702b404e80a30f8d10de0608649092a059a087c10f086d1056616811286df157c0c7855d050214441b3837503be0aec20c84530a42485a0efc1bd0132027c0c7855f0aba0a041b385b90fe6447489892f9004a044c43e83a706de077a1bac18f0abe157414083670a22052420380a110fe0dd490480b1038602541d483072785101e20c845323c2486c298921686eb1574050911d10fe482497c80b10eae070c04a880d07510d9e2558c710fe50a0628883610ab6220c03387270e560dd40a48a1f020a476490185312402127420a4167831e15742af851105020d842ad806702ce0d9c39596010e4e0dd40a48525093a541497c43678502063c2ad806712da0d842af85110b46)) (q (ReplayFast.packedGroup 6 0x11ec13982588057230c547401fa5fe2a3a00ed0c902ba4312005cb571a562d82004c267064202446a78365001201cc37a809700160194b0091a3011a0a42005c0970642099c048896d083e014c2ae801d0642099c048800b0262013c0048d4f00c2554405680530aba114c04b80730dea041420f8365281a0b640c9831f0eaa02c44758175031611c412682510b6e17942f4867311120344a9980430056007c83d908921020a7405c405384ce0c8404880730016013c0308009012e25b426d8053090a09dc22a405388e2014c116839d0a320d52058cd4f04ce0c84048804f00c2062c1b283a680c3099c19080910012025c03986f5020a107c4b6940d049a353c096836505b2038c0758319090a100c030847126a22e6204bc00900e60c8402780970806033405882ba80c30a2c2388061074603ccaea40b18ab6158401783ae80e70c840398003227501cea06807306420d94126800913da106415d823d1a9e04b42ad83892a1601de2b083ae80e70c840274065800a503412f827f04a20194107848503d244ea032c1ef003625b410380538806107c1f88a2e809f0d84061401d819a0ebc28f8a8e800b02c4027912f04aa014cad189cd03de194416c91492a720014066801b00ca0c1c1658aa902fe153c9b082650b7e562c4b69143003a035c0b1837108621c242e940658162013c897825500a6568c4b680652846069a032c0b1009e27340f7805305b2452412a95390ca20014066801b01c60c4caa8833d086207ac2df86452b16412c2e9404f8162014c16c914904aa54e432880a1000a033400d804f12da0194007807b00e6554421893e107720d042258669092e076409c81cb17d9019600d80b100a6013c16c914904aa568c050806501d6038c0c184d311f9019616c914904aa568ca9c80a109020ccc47e854f0305013e058805305b2452412a95a30142006c032800f004a050c0278081013a02ca027c0b10142014c032802505b24524075800f0ca2095400d807727c2110c334867b01420c9c1a680c1009e11c2032c2550036019412d89752609019616c82550ca20c1c0f58481006e0362029c0650232044470c801b000a02c4069825501420334029847f1e4e00dc12d897522ea00a48a481f5028603042d6896d07460b2423580da80a7046408892b7069a006c00280b101a6095406686cf0c3a2f9c4b686c700a6199c218867b07464d041c28387162a0e3a08cc1111c3202c4a00912e8223006c058825511522acc1a3865d022244bc08c80c7064a513c0d34119a25e093c165411184aa0d0c16f82e1156622a424e83470142046408e8141036a01ec08841b58102004c97c411d84aa0d0c1708ab3115212741a381b52aa24d3c0b18f26823309541a182e1068e077c45440d384aa028406986c705c219ac08e834703a604640efc09900e65544226917483a71b1c16f89cd225e093c16580d78132035c107411d84aa034c363866722b6386415f81b5023250c489741198ac20ee2069c255048e1e44220809b1bce158479340b1800a100c1f880cd0d9e006c1d183db0e7a4e3440280b112da034c23280db08f24c5c1ca855d0891034e2ad80c387ee0e5428684708163001420180cd07b60e4405882c8800b00144b6404f87460f6c1c881a512f1001600286d3009e0aec1f880c301b6034c41387c310ea20ec00d83a3072244a424494b903de0f144ea80c081a7036c02783f7065e14041ca404f83fa013c061c0d301b5001600d80c30036028412a811d03fa0014aff81190c7e013c1928c2d089a156c12c83890976113c97a40d3872213744b6801b08ca0f6c16480d307ed070e27a82c8837b0f3c07c83ac8317062caa841b9858a04542b981ff0d36074a0dbc1b929620b92067c1c9036227e415e80cf03ee42b20d8d285250614c4927419f9572141429385d2831f34543e781c90e1a098c217846d044206c4254856f10461b4c8208ce1047e35f20b3c3b7109905561a28f2d029b07243e789ef085d04fe386836080d301a41638425206609e2085c10b01b504f6393869523d101262e5804f0091030e15d83db0b960e4432684dd0746108c06182c929e611c209cc1091f1e11d422e876c825316e40f58a2518bd044e0848431086a0cac4b6811304aa0dfc094913b06c20e8c41880da825310d4195811304aa0dfc129823d086216e44b683ff033a214ca5e8129027104ee3798e7c827307cc83e8bd72b120c9c28d4129821207bca64812f0745044e195843508620424a69811d0d220464089819d0ab6090448b8129050e2bf40804129a93e0402091c75d1e4d04662dc8188822710c419585b900ce25b41ed843503de044c1bf81eb009e57fc62486c9059e0c941a687b7033e0c3a089c431086a081c0f780670656047421d85b912da0ffc084832d0226134425f844d0d961cac7ba8bc505463c9a089d32f0f664e5c1968067022615a4395834d0519044e3c68539025e0d2a087c3950217146423841098abe158c89d40fb938e0e6a078c35f077a0e0c1168236812b1594547801b086a025419b870d01220b24485896c812b006c25883db012202544b640e98cd602ee24e92f881674be40bf409585b20cdc3868095059a2a3a04ac6790129024600d82a680d716b4369870d0f860b2409483f68037006c0668091016601acaef95db025a) (q (ReplayFast.packedGroup 6 0xe202bc00325a6158c277801705162aa401cc1011316104a01ac003002e004c01c92d307ca13bc01d803505160a2414f878b155200f620981008073000c2ad85610026005c01c84ef007600d401e828b0512102c14f94628073156c2b084bb000600fc01c828905160a7c27683ed033a158c2ad800f0ac2005c029862700ae50c455494232aa211ec4dd8065182e016c5d4406580064fc4871889306762072031c0bf06b1016e386805b1eae2de456c8c0080b715bc18b852b16ea07ec5f940579896014e00186ff0dda02d201ec03d02ed0036001856107e6300ca2686ef02ce0c04381400980064fc40928003002e3b7419a8ea91baa2fc484d8fba800b2a3c0fd8eaa800704240018005260e06740048065086900264b6806507ee0034004857707210026267870d0da6040c9cb9331001a029400491af0721002621d80090cf6447415d916d075d014636787130f863cb43e68136809f549c0ce400580c60014211400982120022017c3cd01fd00260018063001200140328431005e25b41d1837f019a1b3c03184270e261cf49c68b0f01f500be00183da801306a4001d30700a64c1c2ad8835260e158400180090c7e10c4027802f2852109c0334009a60e1584027802f0012000c15d832b12da1e4c06685af0da6109c028402fa60e158401740518e7a0e441fb82c9099e193a017c051005e000c050896d0da6533433d85bf12124c1c04a8dad07220fdc1ca80570b8a113421895ff1859014619583f1057625b436987c3272e0e441fb804f0f3e0eba017c00900064c1c1c88a8f12da0a9c16487091216576420687b300b60672004c0030dea00bc00481e0805f01440328431009e03c40668069005e0aea034c05100ca10c40279429084e000c033c05b0f85014698380030f2620d2001d30700a2018c033800300d215841f185bd010601dc79788cf00e616e4afe911d297a013c2b1899b13161022039c063010601dc03393070006158479788cf01821b6420c8073010601dc02893070ac207b42488453009d020e983805100c6019c001806907c603040418419011e488498383e301060aec2d8856106560fc41fd86d90c4e17e40468836811f019c031930700a2000c03483e301061064255856101821b64039c07303390236acd896c81070a5409a407780ce01440018069260e0f8c0804073865601da034c0c10c9212543f7806500d101ae05a85e10201019e983855b00d6018c028930700ce0f8c3138135083212ac04785ea80d74c1c02880670ac2018c03580730cf610645eb94d3052a44749dc9441033a1024038407380ce01440318073095601ac14a930700ce1584031805109562f5c9dc83e3033a02ec32988cf020101ce03393070182018c36c805100e6156c0418bd72886534a041d3070ac210d404193070ac2004c2b1808680e74c1c0338561086a01441f1806300e656242ad836d260e02340604073a60e019c031805100e6156c047c0c100c64ee49838561086a023636c8083833a01de15d84470712096498e904d0f5a10f41c74073a7724c1c1f18561223a156c0ce838904b210249909309237a118403b406ba60e019c02883e300c604d4255841900d617ac9838561277201cc971946b0106114422f83ae80e74c2c983856100e6114498f807708be116cab2932280ef01dc9834073a60e1584057809d015a1e0c96d84332aca4a5c22f91bf04d60efa035d30707c604d420c84ab26161584a9d931f00d64ee420984932646116c1d7406ba8be4c1a033c06300a20304324849500ce41f42558419255201ac5e593bb0bcd01ae06084950c922a3c98d83fd07be07dc1ae40678182125432493b9081e019c89f40698976113c989806787fa0fda032c561260d018e029930680a34c1c02880538ac20032028c3910e12562c4b680cd260e2a3c5b58076803702ac9d6400d821200344b68051083a52c2006c00d06fe0ebc00d81610629006e04a801b058e0a9c4b68a8f07461b4c0fb827900d25564822401b85660a5c212400d801a0dfc15d896d0036014c14b82c100ca018c07a903880c703bc035896d00ce006c0048293052e0b0c1b58c8700c61c2c02886f1027a468c13983f90cf61a5ca4f8841032e13041a3823d04fa035432b8153019a06f43c9844e80cb014c03282ba80d7006c23e800280cf006c1d1406580120192029c01b12da0aec028805300ca0ba4aef812d2b8e0e8c210815880cb25b438580510385014e00d841c801b00341bf896d1122030436981c10b761c34028806b0e2603343de8128801b0d84029837f066e16ec44882550302562c322800d064a43ac054927f10b22112006c00d011d014e1bf95fd0b720192028c3ff08620cac21a85b900a2014c1bf80658532242444895ff05be113420a405380a225b419b819d0746014c06d4061889a00a2028c06100a21742030c0610f66014406d84cb086a0cac218896d074606141bf8b010225018602880db00ce10d4195843112da01842af83a3025220c41bf4061872a042c028c32b086210d44b6806100a20dfc097850880a316e448480510876156c22b87b280c30fdc267832b086216e421a896d0ac601844848c3d00a101861bf83f7099e0cac218896d074614744b6837f05a60fdc1958431025607bc5eb855b062e0e52029c4dd00ce075c1b0810e8087) (ReplayFast.packedGroup 6 0x1247c9804d0aba56d2024c003001a3b5c59280071f4236c48458e970ec61574024405d8b2a3df43f88b2480ab00345764049801a3b5c0248f3f1a5207dc02a405782ba0f52029cb2529e638aa026c1fb1e1e28ba025c2371d2d00de198853a803f20846f2401781123752006c0170005002e77b8f3a8013425c88d89cb09f23f1a000c003002e240c0018009124a4b4c313819d0e1a158c2ad8561002e072400593570e061b04377800d007206041e28001171a513408f9143013250c41304001951e54c455c800115865494567400d8006002c38186ef033a156c2b18009124a158400f80ef00063fb400b82c726ae1c340dc820b25220034010401f8006002449285611fda005c163800b0e061bbc360855b26ae189c0ce870d0ac613bc1e281b904164a449b38c3a801b000c00b8b03151e000c00b850d1539002e00180370dfa005c2b1855b0392002449292d30ac2002c2749567001a0b1c025810114763cbc124830b003e018a025c003006e1bf400492d300962aac28980ad1a7d012e0018009124a15842b1800b09d200347f6801701de156c0e4819d0e1a0d4c010cab9186228ba005c003006e005c2b1855b0392002449292d30c4e06742b0891d09de1b140108241082600b405780ad01462aa426a8513207a2eac547800b1572012c61881fb1fb21f3c4f7404b83921c341ac83c70f9d002e00180170ac6156c0e48037123a00249698021082602b42898bab124a13bc36280a30c4e07bc0054021800600dc27786c5123a005c2b1855b0392002449292d30c4e06743868561020228ecb028f2f0812144c5d58a8f2a62012c7ec832315721e1c01086d3069a07bc02e804d119e19941e38b56809b000ca9880dd15ba37d4570404b8006005c2b1855b039200dc2b08009020228ec2898bab033a0e2c27784d5123a1024b028925018a082c0018017039230c41ac8983165900de00186fd002e158c2ad81c9001224949698627033a1c342b083c509ce13b4111800d058e08447f680350d9616ac1918037124e50141848154806f000c00b82c71756031461890d2806b000c00b81c90095002600185630ab6158400b81c90012472402b80350dfa00dc27384ed0446176c25a800d0d96012e55591131756018a01bc84d081e040201ac0030012156c2b08057002e158c0e487030d821bbc01b84ef282a2e3414740098006318c0018009006a005c2b1855b039206742b0884d00a613bc02582410e9a102c016809d015a021426a851317560132029c00309d200d42b181170ac2564c07780170012213437e8627033a1c342ad8fed09760b1c191864702020904af4840b005a182c30789d7015a037c16c933b2aa205340db80cf033d012e004804a809b000c1058017039230c40868052801300d42b1855b0ac213b401b84b5001201340018aab002e07241918bab05fe018a026c003006e002455586c7006a158c00b8561109e13b4273855b0392189c0ce870d04464d541d884af01460c8c5d5959d033e063a004c4e70012182c1114009800613b427380370ac212d401a8563002e156c0e4862700122eac323804d00c7000c00b82c700422a3a004c0030ac6005c2b08c030ab606743868927280a513408d9449068a0c247e78009033e0532029c06314e500de00187030dda088c2ad856102b500d601a8003002e158c2ad81c90072135c27480370096326c205860f15522a3c43189ee806f00e42ad856103de014c01b817700061b0427484d7002e158c2ad81c90c4e06743868561193657a4205860f13ae02b481e84d50a2626ec5d583c714e9014e0018039296e135c2b18561002e13640ee804b00ce102a025c55b0ac205da01ac56109ce213c01a820f0006014c38186ef0dda158460190a109ce00d442780290762158caaf82b918a2012c0c8405389ce158c00640218006005c0e48a94801b000c01c801715a6156c00689250a06014c1918c290bb60aa4365400d8006005c1918003006a00e4032802100d250145558927068a00341eb92d30ab6005c0ce825903922b4c2768561078a1bbc18485c10dfe1b2c10780290c4e10b42d5938b2abe198c039814d056657bc4dd850a80e71c347968a191eae3f240fd806280d3000c2ad8017039213b45d5400d8006005c2ad81c909da00345d54065800600d401c801715a613b40ce855b0ac21bac4f983230b820374107955f0756019487182711a69019600186eb0756219432383d71eea00a409d817d0cbe052407687288043158401a8039033a156c0108003002e0964a988a8f03921c3437692d30dfe0fcc60184bb166e189c1918ab9076611bc0a58ad90f9e06c2010c003002e1584a98803500722a3c569819d0e1a008402d86ef11162ae42e083d7041e00a4aaf88c7047a36e45708ad922d629d202dc16d000500063698b5f15e2000456840398006156c2b084ef0ac6005c01c8a1100ae58140ab831d0515015e0018925097500e627785630072015c032805a80cf02745548f2680cb000c492885e80b7000c02d870280af000c01c84ef0ac600d402b80530dfa3804ab74057800613bc49284390dfa559a01cc00300721bfc3768439016900e6001803909de158c02b805b8dda04044c5840e80af00e408080570c1627ea02bc4ef006a158c363956e8073000c2b0856309de4b4c02b8a01013a)))) (q (q (ReplayFast.packedGroup 6 0x3d5420d80cd228500960498009289e004403b8085289a047c01280e50156104c1a286a1222e272c09c4093a7960026034807700220214049814b057e031454780c708260022049c077010a024c04e815102ce2e3489090c1222e16640b0409d812601a40428077095604c400881030abe030406686c30f22021404e8949222e217c7aa815a813b021409b9116812701a403b8011010a02d404e8001082600940098103019a0b8c0838949151e445c09b80931ea9031e20d8f55019a0b8a04ec0b5013a02b4249849f223e031c0708085171a448488b859702c1031e24f84930b52157c0a040b5802201dc004409382ae05d405a817502ae021406380cb171a447c60580850b22024c0b040b5a19a0d0c36180c0812716742cb927c80d301dc02c911f0126064c03b8059223e4afc07f80930206191c2af84730bc20a2a02cc4a50169004603b819f010601641148af3030a2af4a178011226201a4081911b0246029c04281c7088a445c09c8149036e19f427880cd042606fc73141c7810a075a091c0a7010a1234091419f810601dc515412382b64bb205ec0bd0b3a120c7c790011ff61aa40e341099baa14646d540afaa5a2b642d68de0814f02bc053808502122a3c041916121d6089481040af814e02bc091911f032715740c94123820601dc09140af810a403418b80851fa9029e03b80852042040c0e781c9055a02bc04180a7010a4b7411481e5004e52a41a18413285e45fc0a440a783920ab405780830452009c0f282af29520214547819f22620d0c5158413285e029c06681d325e6075e976923d09f205220e9c2751bda3ae460290b8814f02bc32381c50b7a157c0538473223d07260e481cf951e43ac10c8085010639aa0e6c0cd0205072e7b38f6f0cfa3d920e4c083045504260698108838b01dc049c093223e02d609180b481274afc25d820d01fe0fa40498647224506a627981b4807f0b8c01f83f30ac21e020c2c2290456009c18d415d8aee0d820a8c01b2791048e091815d0446446a091c2f9223103fe88d81512231029e17c815d22324ffc88d40418082442a048c6d10da6022202bd2b908d901060a8910c807b015c52a403b8002420c88f803b030a00f404880ff03520fd408086011dee01cc020403d8076420c053803d0201029e841911f0076061407f800100150246061908280170fd42ed800a808324f40838d11226601041e5403d8002545c207403b951e0004053908321ea00ec49e81052a2e437c048822f222215949cc817501a600f2053d0830002029c08682a101fa089a006c00d0245000e2878002838700347924007800e000a0e0c75b0005036600680d8831300340c441bd801a08720dcc4fd000506de006961882cb059400141b5801a2c0a016c02d000506c625780028353472400141a78c32000a0cfc00d184d065e001800d0ed5064e0068c1a832300345a8418f801a27e2073c0e70005062e4d08002830b00346144183801a30ea0c0c00d134d05fe0068a8082ef0034a414175801a2aa20b6c00d15ed059e0068bac82c30034566415b801a2db20acc87b0005055e006943082ab0034596415392ce000a0a6c00d1a0d052e00692b6829300341884143801a29e20a0c00d038904f61ee8002827700346ff4139801a1d4a09bc00d080904d600682c4826300349be412f801a3a72095c00d15d504a60068ae4823b375c001411b944e000a08cd3f10005045e0069422822727cc00141119116000a087c00d0f150436969800282171da40014109839e000a081c707000503fe37f800281f71bf400140f58dde000a078c00d1dad03b60068ece81d700345e640e3801a3bb2070c00d0399037e00681c881bb003457a40db801a3bd206bc00d1de1035631e800281a7190400140d1801a380a067c00d058d0336321800281831c0c00140bf801a39da053c0030076563c86f9111046a453432080bf2b1e52a4141403b8006190c06080cd0076076c8a6886f16ee038406f80a7294e515c9df40cd801a000c8a690df046a444415082c72906414ca788b1c8183000c32180c10122437a060c003001a190c06082c7019d030600180cd0c860304067d14d21ea08cc88840cd8006249408240c1801a09ec88f8c29019a0304ab340cd80062494001800d0abe2aa4a18824929160c8c614833701c2037c77b837308f6515c18f85b910f650ca062c00d188903062758438814f029c13780c10865030e2ad93d88183104c0578226814f000c0ed958f0bbe0f6405386ed1dee082429740a78006076c01d90a9014e1bbc77b40bf801a30ec0fd871f058902ee00688628173003417b405d8166017412e40b3809a2fa2058c04d17b902a60268be2814b013453640a39572025e28c850d1b4902560068edc812343d4118914c811f141c6e0408d86622082044c04d173502169ab8002810724140014077a51e000a039c07f066a3e3a034c02722ea09441a14067801a362a029c00d15fe362a026cf7d00920134029800d1dae3e3c75e8e2a80a701247158db1001a000c168804d1f42014c76b8f8f0356012439a86270c863e4c54782451c5207ec15887b7069a0d3c9f88e970f6234a2032c003001a1bac12a88811e49014e7be804d062e3e3a026c003000e3e84024800d1dae014c6d84049951e000c02e8f8f000e36c47878fa10e12) (ReplayFast.packedGroup 6 0x342b18565079612ec59b9132801b002c0108ae1000e000c5478ab9021a044c06a80230c4e037c05d89ef05c606c4671810109762d5c2b090930561002e0038003169a2a3c08680230016003401e8317030212ec2b2812b13dd0036089800301aa043401f400b8006044c1d881b08007002c55c802115c21b4c0018565001a046c014802b265d003600080070419002e00080070016025c6ea400b951e000c00385650042002c00b80f7066a046c7c981fb2b6a012a005c003001a001c0bf85650016008c0898627171607bc039811b001e3e4cada86371f29003e01080070a323aa47ab8236801b000c00780030016008c5d58927016a003464b8a8e801f2a3c00580231756249c05a89ef001b0024182811901ea0664089944904360062001c00900060c1400380df00162eac004800305fa069c55c802115c20b4c369834d022600340f782e70f661f1453d86b7067a00a400780cd00d5003e55c86d30226001c01480cd09750036004800305fa069c1c08305069a001c01180630386008411e829b00023c3a001c00701be002c011811d0216046400182ab094600b4000944917562a3c049800d288605dc4f78b8b0036140417d400d8042046408e810b0006128c0169449000e037c00581451756037c4714003801e00b400081130006033408c810b023a001c06f800b004603d4208944917562a3c03c801300220094035833d0386026c0064013819a055c882806b0079000e00380f50026009c001819c804f03d4009810b00b258240898021000e037c00580230c4e009c36d8bab151e2b843578b4b056201dc84981ef117228ba009c00f00262f1c33540138046003c016818b059e0464a248021000e037c0058013033a19ac048802702c62eac014879b05ce2f5445c402980422b84387953126c5004e0148023001e00b40c582cf023251242b4800701be002c07a804302ae004c2b0866b004e10ec019807b050a07bc1738bab0f66024c9cb878c806702146a6866d1a3e14d2009c0290026003c074810a80530024011800f005a062c16d81190016001c07a820f0066010c04f809902ae00a44ba8081050a00d2019c66b00be0182016c009004603d416e830d063d003e085811d000e037c0058023022603d417786c702fa0c7c05c8d3f03160674007821b010a00b436d8693067a070c067866d031e021c8f391e523c60744827402d8226001c07a80cd0bb616e44fa82f30201009e0038ab91baa14640444021804620fa005c001020a04f4005811b021a001c0108a8f00ae009c55c8ce51bc2376c7588066804f0084003800b0236015c547806901de188c3ec80272566053467e81af00660e62013c237145e3aac35881648043000408285650042545c005811b127a05c414580f5021a4e645b7810f2a920402010c0010016046c49e810d2a2e03f401180f50b92504c0738f3b1a220eac010828502ea07040878159005a0402010c0230016046c086800101fa545c2e480e701de3b0401386af0041009e005811b000204340118a8f1d8203f4a8b85c901ce001c07781130c4e55cc03480af145e0422005c0012a2e001c08980f50016009c08086890975009e08980f503625522011c00100120c0c07a8113021606cc9db81190c120abc4fa81e703c6009c011845509ee19aa05cc00901ea0c140cc8024816b001c0bf81c102ee05ca056cab9035e3752012c007004900ce01980ad1ac2001c6a481910a1a05b2056c191006602b46a4835111de157c5c840ad83222ad40b6405b80b60022024c007009202b405a87090e1e141c74f40b581220124055808f834a001c024808f18a61f64283812f072d02b604882b305b2029c09f8242815704fc0c181a50566001c6ed901b21163aac16c80a727622be455d40a78aba40f423f91490f2209548a181951e3d0276004805b00920414048809d0172029c0d290350732575c3ec87b50f5602ac2838fc08157141c0d08dc0813b002402d8049013a029e55c855d2a622e8c244409d80120274082903700b6012405381a507321f643da91db05da157450c40a7834a07bc1cc87d90eee558c145409d8012041402d8049010a082c8f88c310a0e07e46114093809229b2042c2671e1e2a3c04282b5020a033c83b408581ba020e0788507012901e608280cf03223c3c83b4077820a2a3c55c8ae1171622e48498ba680b305d45f040258086046200dc09502aa04ac3ce40119e52523c26140098012009408180cd04160044215808300b201dc547806900363d5494d942f09f2425a034cd9f0191009601281c480b3002406740258022168400480cf00ee0094883805907fa06f45474059801206d2012c0090022033c03b92bf004a06d496f4025802201dc95f92ef02ba029a008c077223e016400480a7019e020c00881030c4e03341058a8f0036057403486dd252206f4012855d1fd90096a01882926620094068892b00cd009615a925319ed006e004820b019e07e40da92908023447c04181cd004a004454780090416033c053808500d21b7494e9291003605440de822b251101a60c18e5912fa038a012c009019e0614012841327723142012c4a1093e02140a581cd0012029c105807903fe04d408a83570b2e4ba2008c0090416033c2cb8115253606a49484009810600440348009004a02b40ba8121151e)) (q (ReplayFast.packedGroup 6 0x4e33a8636800b003454780130036001400380031c9e140471d400583f6049c31681fb0c4616b438892c5002e0bb41e483d30f662d9c43a88370dbe001438c85f9003e13cc00e401f8da60b5426686bc80370034547862d03f6188c2d686d300b6000c00d8507003e01f47fe871107920f4c26f82ed0f663f5436f81790039007e0068847151d007643a8837000a1c642fc85fb0916011c10b81bb0801006e31685ad0662265a006c00d151d006632381b8801b06e40068001019a006c55c400d9bb60064015800d0402033c2e5820b00ce2b7c0dc862700d237b482280071baa02bc086939a803300ac00c810d1c9100660dc800d0b9601a438482010c4e02ba006c0290b96006433d80051bc200740068d81000236c40dc810d0662019c31388211bca4bac0b58565047a10ec0b180251751003600081b9000a37840868db10c4e00b4006401d800236c40dc80051bc2043419880670e12189c2e58a191042379401680511b0100660008db100521c5438481b90c4e1b3c2e58019003a007c08683310062286431d4031806215746ea40318002028a00fc001005200646c08db100ce1c240dc86271bc21b7c3548d891b4215740564019800236c438481b90c4e007c6f086a91b42157400c401f800236c438481b90c4e0434198801f0372043431385cb04aa53342df8607031219ac0f7803f26ce0404234876e805b19ec00294cd1bc100a60008ded037200a4069800302a600b431385cb104237945828d6f1bc200c450c952508ce1c3438790490cf60cdc6c08429085a0d6c6dc825500e23d0a018c0031ade1b9c0038dd50b96019c2b28031175100b66f68001037200a406985cb005a02241e88da100663794125870b000e375400181b90c4e1b3c0338d6f17523784425954d10720d3484f867b021500ce0038dd50006172c0338b051ade2ea46f086e7006306ac01882b302d2057c6c04031800635bc0dc862700ce129c1cc8d810fb60bd4032402d8aca304c015c0011b6100a60008029066205ec2b280888053172c0dc86470c4e37b40018197003d009e06681b8804b132c0c3402380023e8200ec0531bd9006600c8dd4803701fc6d840198a02370200bc4fb006d005600080a480130004059400580b606e40048005002a17b433d80cf0222534c88e94a926da005c09281b5129643a200bc0cf151e2ae4550819103ee01049e3802a802b00140dc86270e120334547801515722d5c9598ad8802b00140dc86830d0a1c2454780cd00d2082c06786270bda434c0c18017008a0854015842b0852437c86c801920ae006c00a9073029a3fb49e2856113de030c0d180bc8037138c0008054803302dc0c1803108c212b43fe874b00de01b415a8677029e04ec00a40178472455410f879519ca3fb431180f70ac234a200ac0690306500c41987bd05da1c7c0334005801219ec0028ab901ba2cd400a8ae106a2005ca69823d053605bc5a6855f0ab63c3a00bcae115722a3c5ab81fb217254c42ae8024802b0b64328914904aa0d3409686690ff21382007c55f1ff5001633d81b90012003c38480051b02019c00a8ddb1b822ad46ea855f0002023c5d44015819a04946e040058372002454786df000a00540fd8018802b19ec00780bf151e189c99780150f6617d48bb80170033038c0668018802f131c99787b9105e17541e280390105003e898865121ae1e841bb8255003a003c7008022800b2a3c33d80092262099c0dc86270cfa1a0c00280ef01ee03cc00b80290036194486b837704aa003c011d159022e2eaa00dce970ac62f0a00bc005151e06e40fd800101ee3c3c7c9855f019a01ca002ca8f0012099c0dc867d0d061a1433d801703de07ec0f880010036007474b8005019a01fa00ec25501b1006e1a8813307d6068c0d6823d174a534c51a401780020bb43da87d90d0619f40dc8627151e099c0148009002e3a5c05980750319005e341867d0372189c547826700520024384867b0036053c2af8565157e146400b90d71ead006e0dc8627151e0bb43dc87990472085411d86830cfa099c01480090bda19ec082801b019a44749b6837880370bb43dd877d0012006c7558c0d05b245240d2956080370acc17687b50fb21ee441780090e2a028413381b90c4e19eca0180230036012400b82d9014d006e05d8027072d00260dc80090c4e19f434185ed0e2a1c246f2801d0036033454780db16c209d40fd862900521264759401b8bda1c549f2867d003500ae86785f721b5007633e81b9151e0d346f286d30c4e17b438a870901b62d8400e80cd04ea07ec0158f9901ee1aa431181cb0fb215942ae8143072d00ae0dc80cd0cfa1d640278fcc80534d947719223002a0adc0d181d4804f0d341a88ab31d51009657085650176488a011c1af2446008c28c8d2901663a5c328834d028d008e38b8571274e3df40cd87d880431c245ab8ab916d62c5a00ecb61003704947e64019824a025200bcbc30abe3aa2009c2ef00b50046001805a801303ec004400f860a0022006cde5011a376a005c07f024a02c2001c00b00060434003800100e5002e0038003001e0434859800b02fe043c00680bb0039003e0048003022603d40d8860707760bf4085400d800642cc005810f000e043408980d50ac615941e58b3707de44ca005c003021a044c06a80070016) (q (ReplayFast.packedGroup 4 0x189c00b8ad901ee001c0dc86270aca0082003c565110d000e00c81b9151e189c009800d0016001c001935f15b1000e0dc8a8f001a189c56c8003032e15947f64007800e00249cd8ffa8017000c0038019151e00240068011001656040cb939b0229002e0068a8f00221c2c001800b032e4052005c00b113a082c067904480231ac40fd816480130044011801b001a2a3c00981fb005e1594004400180023e52009c001002602a403f8b5680272a3c00080b300020034787801680170034071800b151e004c0dc800101e2189c069833118ae15940754013800a035a005c00101c603c400680ed151e004c0454005802a001400580e2802b002c01380010251002e002800b002a13fc005801d000a157c606401b80023e4a00ac01b0017000400e80270016005402e939b16990056013855f002a25ac537400b8002009c039855f0002009c005401d8002053c0268005003a2d5c1368001000a00340a7805b003a2d5c02680f90da602ac04e401d8002053c026802712d601fc59a401b800a2d5a009c0f701b900260008f3e800b00140048565001a0014547800103f618b4ada8636800b0034002801101ee006ca6f80130aca2c62009c00d151e07ec31680128037003400280f7151e18b4384801b0aca1aa458b401b801a001407c80f714f5) (ReplayFast.packedGroup 2 0x600140868b5d0006043400085071f8d000e00181b901aa00145ae800303720354002807f0001000e009833f00120034001800701ee2d5a003c003002615947af8007007612a4007400788b2323a001c00d002600240dc8a8f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32450 : (runProg 6 (evenMask 217) (s32450,get4 s32450 0) p32450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h44 h56 h64 h68 h76 h84 h90 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s32450 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z5844 u56 56) u120 120),(R u1 Z4 1)⟩,⟨Z884,(R Z4620 u107 107),(R Z7131 u28 28),Z884⟩,⟨Z1787,Z5036,Z1787,Z1787⟩,⟨Z2642,Z5438,Z2642,Z2642⟩⟩,⟨⟨Z295,(R (R Z3978 u76 76) u84 84),(R (R Z6742 u4 4) u68 68),Z295⟩,⟨Z1114,(R (R Z4751 u76 76) u84 84),Z7455,Z1114⟩,⟨(R u7 Z1986 7),(R Z5138 u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2840,(R Z5533 u107 107),Z2840,Z2840⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z6822 u4 4) u68 68),(R (R Z487 u76 76) u90 90)⟩,⟨Z1370,(R Z4842 u76 76),Z7796,Z1370⟩,⟨(R u44 Z2243 44),Z5240,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z5656,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4400,Z6933,(R u7 Z719 7)⟩,⟨Z1597,(R Z4921 u90 90),Z1597,Z1597⟩,⟨Z2431,(R (R (R Z5337 u56 56) u90 90) u120 120),Z2431,Z2431⟩,⟨Z3469,(R Z5760 u107 107),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z5867 u56 56) u120 120),(R u65 Z30 65)⟩,⟨Z954,(R (R Z4663 u56 56) u120 120),Z7179,Z954⟩,⟨(R u44 Z1829 44),(R Z5063 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2663,Z5462,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),(R Z4023 u76 76),(R (R Z6759 u4 4) u68 68),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z7530 u28 28),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R (R Z5159 u84 84) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u120 120),Z5559,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4243 u56 56) u120 120),(R (R (R Z6845 u4 4) u28 28) u68 68),(R Z545 u107 107)⟩,⟨Z1427,(R Z4863 u76 76),Z7847,Z1427⟩,⟨(R u44 Z2259 44),Z5270,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3254,(R (R Z5684 u56 56) u120 120),Z3254,Z3254⟩⟩,⟨⟨Z761,(R Z4478 u107 107),Z6986,Z761⟩,⟨Z1649,(R Z4945 u90 90),Z1649,Z1649⟩,⟨(R u110 Z2482 110),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3522,(R (R Z5787 u56 56) u120 120),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3806,Z6301,(R Z87 u68 68)⟩,⟨Z1038,Z4696,Z7262,Z1038⟩,⟨Z1897,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1897,Z1897⟩,⟨Z2700,Z5482,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z362 71),Z4079,(R (R (R Z6783 u4 4) u28 28) u68 68),(R u71 Z362 71)⟩,⟨Z1210,(R Z4800 u76 76),Z7613,Z1210⟩,⟨(R Z2080 u120 120),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2956 121),(R (R Z5595 u56 56) u120 120),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R Z4292 u90 90),(R (R Z6868 u4 4) u68 68),Z641⟩,⟨Z1490,(R Z4879 u76 76),Z1490,Z1490⟩,⟨(R u110 Z2325 110),Z5291,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3333,Z5715,Z3333,Z3333⟩⟩,⟨⟨Z800,Z4551,Z7037,Z800⟩,⟨(R u65 Z1704 65),Z4973,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R (R (R Z5804 u56 56) u107 107) u120 120),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z247,Z3868,(R (R Z6723 u4 4) u68 68),Z247⟩,⟨Z1073,(R Z4734 u76 76),Z7337,Z1073⟩,⟨Z1937,(R (R Z5106 u84 84) u107 107),Z1937,Z1937⟩,⟨Z2761,Z5502,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z422 65),Z4119,(R (R Z6803 u4 4) u68 68),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4823 u56 56) u76 76) u120 120),Z7715,(R u121 Z1280 121)⟩,⟨(R u44 Z2140 44),(R Z5202 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 Z3030 57),Z5627,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z679,Z4344,Z6901,Z679⟩,⟨Z1577,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1577,Z1577⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z5311 u56 56) u120 120),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3424,Z5741,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),(R Z4591 u107 107),Z7067,(R u65 Z847 65)⟩,⟨Z1751,Z5014,Z1751,Z1751⟩,⟨Z2602,(R (R (R Z5409 u56 56) u90 90) u120 120),Z2602,Z2602⟩,⟨Z3620,Z5821,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z5848,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4635,Z7145,(R (R Z911 u84 84) u90 90)⟩,⟨Z1794,Z5040,Z1794,Z1794⟩,⟨Z2646,(R Z5445 u107 107),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z302 7),(R Z3990 u76 76),(R (R Z6747 u4 4) u68 68),(R u7 Z302 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7491 u28 28),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2851,(R (R Z5539 u56 56) u120 120),Z2851,Z2851⟩⟩,⟨⟨(R Z491 u90 90),(R Z4184 u84 84),(R (R Z6830 u4 4) u68 68),(R Z491 u90 90)⟩,⟨Z1375,(R Z4848 u76 76),Z7816,Z1375⟩,⟨(R u44 Z2247 44),(R (R Z5255 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5665,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4416,Z6941,(R u7 Z725 7)⟩,⟨Z1602,Z4927,Z1602,Z1602⟩,⟨(R Z2448 u107 107),(R Z5348 u90 90),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3491,Z5764,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z5871,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4668,Z7212,(R Z967 u84 84)⟩,⟨Z1847,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1847,Z1847⟩,⟨Z2668,Z5469,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z6764 u4 4) u68 68),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z4788 u76 76) u90 90),Z7566,(R u71 Z1169 71)⟩,⟨Z2041,(R (R Z5163 u84 84) u107 107),Z2041,Z2041⟩,⟨(R u57 Z2938 57),(R (R Z5569 u56 56) u120 120),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4256 u90 90),(R (R Z6850 u4 4) u68 68),(R u44 Z559 44)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4867 u76 76),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2263 44),(R (R Z5274 u56 56) u120 120),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R Z3259 u125 125) u128 128),Z5691,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z772,(R (R Z4504 u56 56) u120 120),Z7002,Z772⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5375 u90 90),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3534,(R Z5791 u107 107),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z6419,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,Z4708,(R Z7297 u28 28),Z1047⟩,⟨Z1909,(R Z5089 u84 84),Z1909,Z1909⟩,⟨(R (R Z2717 u84 84) u120 120),Z5487,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4087 u107 107),(R (R Z6788 u4 4) u68 68),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4804 u76 76) u107 107),Z7624,(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z5602,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z649,(R Z4312 u90 90),(R (R Z6873 u4 4) u68 68),Z649⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4884 u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2332,(R (R Z5295 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3372,(R Z5721 u107 107),Z3372,Z3372⟩⟩,⟨⟨(R Z807 u76 76),Z4559,Z7041,(R Z807 u76 76)⟩,⟨Z1720,Z4985,Z1720,Z1720⟩,⟨Z2556,(R Z5391 u90 90),Z2556,Z2556⟩,⟨Z3593,(R Z5809 u107 107),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z267,Z3876,(R (R Z6729 u4 4) u68 68),Z267⟩,⟨Z1077,(R Z4739 u76 76),(R Z7359 u28 28),Z1077⟩,⟨(R u110 Z1952 110),(R Z5113 u84 84),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z5506 u56 56) u120 120),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4139 u84 84),(R (R Z6807 u4 4) u68 68),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4828 u76 76),(R Z7738 u28 28),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u110 Z2169 110),(R Z5207 u90 90),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z3034 57),Z5634,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4359 u56 56) u120 120),Z6916,(R u110 Z687 110)⟩,⟨Z1582,(R Z4904 u84 84),Z1582,Z1582⟩,⟨Z2401,(R (R Z5318 u90 90) u107 107),Z2401,Z2401⟩,⟨Z3437,Z5748,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z854 65),(R Z4596 u107 107),Z7075,(R u65 Z854 65)⟩,⟨Z1755,(R (R Z5018 u56 56) u120 120),Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5414 u90 90),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3645,(R (R Z5829 u56 56) u120 120),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z5854 u56 56) u120 120),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4644,Z7155,(R Z915 u90 90)⟩,⟨(R Z1816 u107 107),(R (R Z5048 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,Z5453,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),(R Z4002 u76 76),(R (R Z6751 u4 4) u68 68),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z4766 u76 76) u84 84),(R Z7512 u28 28),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5150 u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2865,Z5544,Z2865,Z2865⟩⟩,⟨⟨Z503,Z4213,(R (R Z6834 u4 4) u68 68),Z503⟩,⟨Z1384,(R Z4853 u76 76),Z7822,Z1384⟩,⟨(R u44 Z2251 44),Z5261,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 Z3181 62),(R Z5672 u107 107),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4439,Z6968,(R u71 Z740 71)⟩,⟨Z1606,(R (R Z4934 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2452 u107 107),(R (R Z5354 u90 90) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3503,Z5772,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z6051,(R u1 Z42 1)⟩,⟨Z974,Z4676,Z7242,Z974⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5075 u84 84) u90 90),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2675,(R Z5473 u107 107),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z333 71),(R Z4047 u76 76),(R (R Z6768 u4 4) u68 68),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z4792 u76 76) u90 90),(R Z7591 u28 28),(R u71 Z1175 71)⟩,⟨Z2057,(R (R (R Z5169 u56 56) u84 84) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2942 57),Z5580,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z620,(R Z4271 u90 90),(R (R Z6857 u4 4) u68 68),Z620⟩,⟨Z1464,(R (R Z4871 u76 76) u107 107),Z1464,Z1464⟩,⟨Z2310,(R Z5279 u107 107),Z2310,Z2310⟩,⟨Z3318,(R (R Z5702 u56 56) u120 120),Z3318,Z3318⟩⟩,⟨⟨Z778,Z4523,Z7016,Z778⟩,⟨(R u65 Z1689 65),(R Z4957 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z5796 u107 107),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R (R Z6714 u4 4) u68 68),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z4719,Z7314,Z1054⟩,⟨Z1920,(R Z5096 u84 84),Z1920,Z1920⟩,⟨Z2735,Z5492,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),Z4095,(R (R Z6794 u4 4) u68 68),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z4808 u76 76),Z7631,(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5607,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z653,Z4331,(R (R Z6883 u4 4) u68 68),Z653⟩,⟨Z1557,(R Z4888 u76 76),Z1557,Z1557⟩,⟨(R Z2347 u125 125),(R (R Z5300 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z5728,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4570,Z7050,(R u1 Z814 1)⟩,⟨Z1729,Z4992,Z1729,Z1729⟩,⟨Z2581,(R Z5396 u90 90),Z2581,Z2581⟩,⟨Z3610,(R Z5813 u107 107),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z271,Z3880,(R (R Z6733 u4 4) u68 68),Z271⟩,⟨Z1088,(R Z4743 u76 76),(R Z7401 u28 28),Z1088⟩,⟨(R u110 Z1961 110),(R Z5120 u84 84),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u62 Z2780 62),Z5510,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z446,(R Z4151 u84 84),(R (R Z6811 u4 4) u68 68),Z446⟩,⟨Z1353,(R Z4833 u76 76),(R Z7752 u28 28),Z1353⟩,⟨(R u44 Z2191 44),(R Z5213 u107 107),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u121 Z3055 121),(R (R Z5644 u56 56) u120 120),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u110 Z696 110),Z4379,(R Z6922 u28 28),(R u110 Z696 110)⟩,⟨Z1586,(R Z4909 u84 84),Z1586,Z1586⟩,⟨Z2407,(R Z5325 u90 90),Z2407,Z2407⟩,⟨Z3446,Z5752,Z3446,Z3446⟩⟩,⟨⟨Z866,(R Z4607 u107 107),Z7084,Z866⟩,⟨Z1760,(R Z5022 u107 107),Z1760,Z1760⟩,⟨Z2620,Z5419,Z2620,Z2620⟩,⟨Z3663,Z5833,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R Z5860 u56 56) u120 120),(R u65 Z26 65)⟩,⟨Z926,Z4652,Z7170,Z926⟩,⟨(R u44 Z1820 44),Z5056,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2658,Z5458,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4016 u76 76) u107 107),(R (R Z6755 u4 4) u68 68),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z4774 u76 76),(R Z7522 u28 28),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5155 u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2872 u120 120),(R Z5553 u107 107),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z540 u76 76),Z4224,(R (R (R Z6840 u4 4) u28 28) u68 68),(R Z540 u76 76)⟩,⟨Z1390,(R Z4858 u76 76),Z7831,Z1390⟩,⟨(R u44 Z2255 44),Z5266,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3232 u64 64),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4459 u56 56) u120 120),Z6976,(R u71 Z748 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4941 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),(R (R Z5364 u90 90) u107 107),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3512,(R (R Z5783 u56 56) u120 120),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R Z6131 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4684 u56 56) u120 120),(R Z7254 u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2682,(R Z5477 u107 107),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z338 7),Z4064,(R (R Z6778 u4 4) u68 68),(R u7 Z338 7)⟩,⟨Z1203,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z7598,Z1203⟩,⟨Z2074,(R Z5174 u84 84),Z2074,Z2074⟩,⟨(R u57 Z2946 57),(R (R Z5585 u56 56) u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,(R (R Z4280 u90 90) u107 107),(R (R Z6863 u4 4) u68 68),Z628⟩,⟨(R Z1472 u30 30),(R (R Z4875 u76 76) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2319 u46 46),(R Z5283 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3325,Z5711,Z3325,Z3325⟩⟩,⟨⟨Z783,Z4532,Z7024,Z783⟩,⟨(R u65 Z1698 65),Z4964,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),(R (R Z5383 u90 90) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,(R Z5800 u107 107),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R (R Z6718 u4 4) u68 68),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R (R Z4724 u56 56) u120 120),(R Z7333 u28 28),Z1064⟩,⟨Z1924,(R Z5100 u84 84),Z1924,Z1924⟩,⟨Z2744,(R (R Z5496 u56 56) u120 120),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z405 1),Z4107,(R (R Z6798 u4 4) u68 68),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R Z4812 u76 76),(R Z7649 u28 28),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),(R Z5197 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z5617 u107 107),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4336 u107 107),Z6893,(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,(R Z4893 u76 76),Z1564,Z1564⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5307 u56 56) u120 120),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3390,Z5736,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4579 u56 56) u120 120),(R Z7058 u28 28),(R u1 Z827 1)⟩,⟨Z1741,(R (R Z5009 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2586,(R Z5402 u90 90),Z2586,Z2586⟩,⟨Z3615,Z5817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z290,Z3885,(R (R (R Z6738 u4 4) u28 28) u68 68),Z290⟩,⟨(R Z1102 u30 30),(R Z4747 u76 76),Z7438,(R Z1102 u30 30)⟩,⟨(R Z1973 u118 118),(R Z5126 u84 84),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2792 62),Z5527,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z459,(R Z4160 u84 84),(R (R Z6816 u4 4) u68 68),Z459⟩,⟨(R Z1364 u28 28),(R Z4838 u76 76),(R Z7768 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2198 44),Z5220,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3071,(R (R Z5650 u56 56) u120 120),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R Z4388 u107 107),Z6927,(R u7 Z710 7)⟩,⟨Z1591,(R Z4914 u84 84),Z1591,Z1591⟩,⟨Z2415,(R (R Z5331 u90 90) u107 107),Z2415,Z2415⟩,⟨Z3454,(R Z5756 u107 107),Z3454,Z3454⟩⟩,⟨⟨Z877,(R (R (R Z4612 u56 56) u107 107) u120 120),Z7089,Z877⟩,⟨Z1764,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1764,Z1764⟩,⟨Z2634,Z5429,Z2634,Z2634⟩,⟨Z3677,Z5838,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z5845,(R u1 Z5 1)⟩,⟨Z887,Z4623,(R Z7134 u28 28),Z887⟩,⟨Z1788,Z5037,Z1788,Z1788⟩,⟨Z2643,(R (R Z5440 u56 56) u120 120),Z2643,Z2643⟩⟩,⟨⟨Z296,(R (R Z3980 u76 76) u84 84),(R (R Z6743 u4 4) u68 68),Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z4752 u76 76) u84 84) u90 90),Z7474,(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5139 u84 84) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z5534,Z2842,Z2842⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z6823 u4 4) u68 68),(R Z488 u76 76)⟩,⟨Z1372,(R Z4843 u76 76),Z7798,Z1372⟩,⟨(R u44 Z2244 44),Z5241,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z5658,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4404,Z6934,(R u7 Z720 7)⟩,⟨Z1598,Z4922,Z1598,Z1598⟩,⟨Z2435,(R Z5339 u90 90),Z2435,Z2435⟩,⟨Z3470,Z5761,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z5868,(R u65 Z31 65)⟩,⟨Z958,(R (R Z4664 u56 56) u120 120),Z7185,Z958⟩,⟨(R u44 Z1832 44),(R (R Z5064 u84 84) u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2664,(R Z5464 u107 107),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),(R Z4024 u76 76),(R (R Z6761 u4 4) u68 68),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z4784 u76 76) u90 90),Z7543,(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R (R Z5160 u84 84) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,Z5560,Z2877,Z2877⟩⟩,⟨⟨Z547,(R (R Z4244 u56 56) u120 120),(R (R (R Z6846 u4 4) u28 28) u68 68),Z547⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4864 u76 76),Z7848,(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2260 44),Z5271,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3255,Z5686,Z3255,Z3255⟩⟩,⟨⟨Z764,(R Z4480 u107 107),(R Z6993 u28 28),Z764⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z4946 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2484 110),(R Z5371 u90 90),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3524,Z5788,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,(R Z6311 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R (R Z4699 u56 56) u120 120),Z7293,Z1041⟩,⟨Z1900,(R (R Z5086 u84 84) u90 90),Z1900,Z1900⟩,⟨Z2706,Z5483,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z363 71),Z4080,(R (R Z6784 u4 4) u68 68),(R u71 Z363 71)⟩,⟨Z1222,(R Z4801 u76 76),Z7615,Z1222⟩,⟨(R Z2081 u120 120),(R Z5181 u84 84),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2957 121),Z5597,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R Z4296 u90 90),(R (R Z6869 u4 4) u68 68),Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u110 Z2326 110),Z5292,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3337,(R Z5718 u107 107),Z3337,Z3337⟩⟩,⟨⟨Z804,(R Z4554 u107 107),Z7038,Z804⟩,⟨Z1706,(R (R Z4976 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R (R Z5388 u90 90) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z5806 u107 107),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z261,Z3873,(R (R Z6724 u4 4) u68 68),Z261⟩,⟨Z1074,(R (R Z4735 u76 76) u90 90),Z7338,Z1074⟩,⟨(R Z1945 u46 46),(R Z5107 u84 84),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2764,(R (R Z5503 u56 56) u120 120),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z424 65),(R Z4124 u84 84),(R (R Z6804 u4 4) u68 68),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z4825 u76 76),Z7732,(R Z1282 u90 90)⟩,⟨(R u44 Z2151 44),(R Z5204 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3031 57),(R (R Z5629 u56 56) u120 120),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u110 Z682 110),Z4348,Z6905,(R u110 Z682 110)⟩,⟨Z1579,(R Z4900 u76 76),Z1579,Z1579⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5313 u90 90),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3425,Z5742,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z4592 u107 107),Z7068,(R u65 Z849 65)⟩,⟨Z1752,Z5015,Z1752,Z1752⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5410 u90 90),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3633,Z5822,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R (R Z5850 u56 56) u120 120),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4636,Z7146,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z5041,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2647,Z5447,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z304 7),(R Z3992 u76 76),(R (R Z6748 u4 4) u68 68),(R u7 Z304 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4762 u76 76) u84 84),Z7492,(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5146 u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z5540,Z2862,Z2862⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4188 u84 84),(R (R Z6831 u4 4) u68 68),(R (R Z492 u76 76) u90 90)⟩,⟨Z1376,(R Z4849 u76 76),Z7817,Z1376⟩,⟨(R u44 Z2248 44),Z5258,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5667,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4420,Z6954,(R u71 Z733 71)⟩,⟨Z1603,Z4930,Z1603,Z1603⟩,⟨(R Z2449 u107 107),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,(R (R Z5765 u56 56) u120 120),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3776,(R (R Z5872 u56 56) u120 120),Z35⟩,⟨(R Z968 u84 84),Z4669,(R Z7228 u28 28),(R Z968 u84 84)⟩,⟨Z1850,(R Z5071 u84 84),Z1850,Z1850⟩,⟨Z2669,(R (R Z5470 u56 56) u120 120),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z6765 u4 4) u68 68),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z4789 u76 76) u90 90),Z7582,(R u71 Z1171 71)⟩,⟨Z2052,(R (R Z5164 u84 84) u107 107),Z2052,Z2052⟩,⟨(R u57 Z2939 57),(R (R Z5574 u56 56) u120 120),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4260 u90 90),(R (R Z6851 u4 4) u68 68),(R (R Z567 u4 4) u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4868 u76 76) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u44 Z2264 44),Z5276,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z5692,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z774,Z4515,Z7003,Z774⟩,⟨Z1659,(R Z4950 u90 90),Z1659,Z1659⟩,⟨Z2507,(R Z5376 u90 90),Z2507,Z2507⟩,⟨Z3545,(R Z5792 u107 107),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R Z6563 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z4711 u56 56) u120 120),Z7300,Z1049⟩,⟨Z1911,(R Z5090 u84 84),Z1911,Z1911⟩,⟨(R (R Z2718 u84 84) u120 120),Z5489,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4088 u107 107),(R (R Z6790 u4 4) u68 68),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4805 u76 76),Z7625,(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5188 u84 84),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5603,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z650,Z4316,(R (R Z6875 u4 4) u68 68),Z650⟩,⟨(R Z1499 u125 125),(R Z4885 u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z5296,Z2334,Z2334⟩,⟨Z3373,(R (R (R Z5722 u56 56) u107 107) u120 120),Z3373,Z3373⟩⟩,⟨⟨Z808,Z4560,Z7044,Z808⟩,⟨Z1723,Z4987,Z1723,Z1723⟩,⟨Z2560,(R Z5393 u90 90),Z2560,Z2560⟩,⟨Z3595,(R Z5810 u107 107),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z268,Z3877,(R (R Z6730 u4 4) u68 68),Z268⟩,⟨Z1079,(R Z4740 u76 76),Z7364,Z1079⟩,⟨Z1954,(R Z5114 u84 84),Z1954,Z1954⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5507 u56 56) u120 120),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4140 u84 84),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R (R Z4829 u76 76) u107 107),(R Z7739 u28 28),(R Z1312 u28 28)⟩,⟨Z2171,Z5210,Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R (R Z5635 u56 56) u120 120),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z689,(R (R Z4360 u56 56) u120 120),Z6918,Z689⟩,⟨Z1583,(R (R Z4905 u84 84) u90 90),Z1583,Z1583⟩,⟨Z2402,(R Z5320 u90 90),Z2402,Z2402⟩,⟨Z3441,Z5749,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R Z4600 u107 107),Z7076,(R u65 Z856 65)⟩,⟨Z1757,Z5019,Z1757,Z1757⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3647,Z5830,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z5856,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4647,Z7158,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5051 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z5454,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),(R Z4008 u76 76),(R (R Z6752 u4 4) u68 68),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z4768 u76 76) u90 90),Z7513,(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z5151 u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2866,Z5545,Z2866,Z2866⟩⟩,⟨⟨Z514,Z4215,(R (R Z6837 u4 4) u68 68),Z514⟩,⟨Z1386,(R Z4854 u76 76),Z7825,Z1386⟩,⟨(R u44 Z2252 44),Z5262,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5673 u107 107),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4443,(R Z6972 u28 28),(R u71 Z742 71)⟩,⟨Z1614,(R Z4937 u90 90),Z1614,Z1614⟩,⟨(R Z2453 u107 107),(R Z5356 u90 90),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3505,(R (R Z5776 u56 56) u120 120),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z6059,(R u1 Z43 1)⟩,⟨Z977,Z4679,Z7245,Z977⟩,⟨(R Z1867 u68 68),(R (R Z5076 u84 84) u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2676,(R Z5474 u107 107),Z2676,Z2676⟩⟩,⟨⟨Z334,(R Z4059 u90 90),(R (R Z6770 u4 4) u68 68),Z334⟩,⟨Z1182,(R (R Z4793 u76 76) u90 90),(R Z7594 u28 28),Z1182⟩,⟨Z2061,(R Z5170 u84 84),Z2061,Z2061⟩,⟨(R u57 Z2943 57),(R (R Z5581 u56 56) u120 120),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z621,(R Z4275 u90 90),(R (R Z6858 u4 4) u68 68),Z621⟩,⟨(R Z1469 u30 30),(R (R Z4872 u76 76) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2313,(R Z5280 u107 107),Z2313,Z2313⟩,⟨Z3319,(R (R Z5705 u56 56) u120 120),Z3319,Z3319⟩⟩,⟨⟨Z779,Z4524,Z7019,Z779⟩,⟨(R u65 Z1692 65),Z4958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z5380 u90 90),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R Z5797 u107 107),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R (R Z6715 u4 4) u68 68),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z4720,(R Z7322 u28 28),Z1056⟩,⟨Z1921,(R Z5097 u84 84),Z1921,Z1921⟩,⟨Z2740,Z5493,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z392 1),Z4096,(R (R Z6795 u4 4) u68 68),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z4809 u76 76),Z7637,(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z5192 u84 84),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5608 u107 107),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z654,Z4332,Z6884,Z654⟩,⟨Z1558,(R Z4889 u76 76),Z1558,Z1558⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5301,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3385,(R (R Z5729 u56 56) u120 120),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4575,Z7052,(R u1 Z817 1)⟩,⟨Z1732,Z5002,Z1732,Z1732⟩,⟨Z2582,(R Z5397 u90 90),Z2582,Z2582⟩,⟨Z3611,(R (R (R Z5814 u56 56) u107 107) u120 120),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z285,Z3881,(R (R Z6734 u4 4) u68 68),Z285⟩,⟨(R Z1097 u30 30),(R Z4744 u76 76),Z7405,(R Z1097 u30 30)⟩,⟨Z1963,(R Z5121 u84 84),Z1963,Z1963⟩,⟨(R u62 Z2781 62),(R Z5512 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z452,(R Z4152 u84 84),(R (R Z6812 u4 4) u68 68),Z452⟩,⟨Z1358,(R Z4834 u76 76),(R Z7753 u28 28),Z1358⟩,⟨(R u44 Z2194 44),Z5215,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3057 121),Z5646,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4383,Z6923,(R Z699 u94 94)⟩,⟨Z1588,(R Z4911 u84 84),Z1588,Z1588⟩,⟨Z2411,(R Z5326 u90 90),Z2411,Z2411⟩,⟨Z3447,(R Z5753 u107 107),Z3447,Z3447⟩⟩,⟨⟨Z869,(R Z4608 u107 107),(R Z7085 u28 28),Z869⟩,⟨Z1761,(R Z5023 u107 107),Z1761,Z1761⟩,⟨Z2623,(R Z5422 u107 107),Z2623,Z2623⟩,⟨Z3665,Z5834,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R Z5861 u56 56) u120 120),(R u65 Z27 65)⟩,⟨Z938,Z4659,Z7171,Z938⟩,⟨Z1821,(R Z5058 u84 84),Z1821,Z1821⟩,⟨Z2660,Z5459,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),(R Z4019 u76 76),(R (R Z6756 u4 4) u68 68),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z4775 u76 76) u107 107),(R Z7524 u28 28),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5156 u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2873 u120 120),(R Z5554 u107 107),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4236,(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,(R (R Z4859 u76 76) u107 107),Z7832,Z1391⟩,⟨(R u44 Z2256 44),Z5267,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3233 u64 64),(R Z5678 u107 107),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4464,Z6977,(R u71 Z749 71)⟩,⟨Z1637,(R Z4942 u90 90),Z1637,Z1637⟩,⟨Z2463,(R Z5366 u90 90),Z2463,Z2463⟩,⟨Z3517,Z5784,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,Z6163,(R u65 Z69 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4688,(R Z7255 u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1871,(R (R Z5080 u84 84) u90 90),Z1871,Z1871⟩,⟨Z2686,(R (R (R Z5478 u56 56) u107 107) u120 120),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z342 7),Z4067,(R (R Z6779 u4 4) u68 68),(R u7 Z342 7)⟩,⟨(R Z1205 u56 56),(R (R Z4797 u76 76) u90 90),Z7603,(R Z1205 u56 56)⟩,⟨(R Z2077 u120 120),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2947 57),Z5586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,(R Z4283 u90 90),(R (R Z6864 u4 4) u68 68),Z631⟩,⟨Z1484,(R Z4876 u76 76),Z1484,Z1484⟩,⟨(R Z2320 u46 46),(R Z5284 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3326,Z5712,Z3326,Z3326⟩⟩,⟨⟨Z787,Z4540,Z7026,Z787⟩,⟨(R u65 Z1700 65),Z4968,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R (R Z5384 u90 90) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R Z5801 u107 107),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R (R Z6719 u4 4) u68 68),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R (R Z4727 u56 56) u120 120),Z7334,Z1067⟩,⟨Z1925,(R Z5101 u84 84),Z1925,Z1925⟩,⟨Z2745,Z5498,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z415 65),Z4108,(R (R Z6799 u4 4) u68 68),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z4813 u76 76),Z7687,(R u121 Z1276 121)⟩,⟨(R Z2131 u107 107),(R Z5198 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),(R Z5621 u107 107),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4339,Z6894,(R (R Z676 u30 30) u46 46)⟩,⟨Z1565,(R Z4894 u76 76),Z1565,Z1565⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5308,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3413,Z5738,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4580 u56 56) u120 120),Z7061,(R u65 Z840 65)⟩,⟨Z1744,Z5010,Z1744,Z1744⟩,⟨Z2589,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2589,Z2589⟩,⟨Z3616,Z5818,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z292,Z3886,(R (R Z6739 u4 4) u68 68),Z292⟩,⟨Z1103,(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z7447 u28 28),Z1103⟩,⟨Z1977,(R Z5127 u84 84),Z1977,Z1977⟩,⟨Z2825,(R (R Z5529 u56 56) u120 120),Z2825,Z2825⟩⟩,⟨⟨Z461,(R Z4163 u84 84),(R (R Z6817 u4 4) u68 68),Z461⟩,⟨(R Z1365 u28 28),(R Z4839 u76 76),Z7779,(R Z1365 u28 28)⟩,⟨Z2202,Z5227,Z2202,Z2202⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z5651 u56 56) u120 120),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4391,Z6929,(R u7 Z713 7)⟩,⟨Z1592,(R Z4915 u84 84),Z1592,Z1592⟩,⟨Z2427,(R Z5332 u90 90),Z2427,Z2427⟩,⟨Z3455,(R Z5757 u107 107),Z3455,Z3455⟩⟩,⟨⟨Z879,(R Z4616 u107 107),Z7092,Z879⟩,⟨Z1765,(R Z5028 u107 107),Z1765,Z1765⟩,⟨Z2635,Z5431,Z2635,Z2635⟩,⟨Z3689,(R (R Z5840 u56 56) u120 120),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z5846,(R u1 Z13 1)⟩,⟨Z897,Z4624,(R Z7136 u28 28),Z897⟩,⟨Z1791,Z5038,Z1791,Z1791⟩,⟨Z2644,Z5441,Z2644,Z2644⟩⟩,⟨⟨Z297,(R Z3984 u76 76),(R (R Z6745 u4 4) u68 68),Z297⟩,⟨(R Z1125 u118 118),(R (R Z4757 u76 76) u84 84),Z7480,(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R Z5141 u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z5535,Z2843,Z2843⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z6826 u4 4) u68 68),(R (R Z489 u76 76) u90 90)⟩,⟨Z1373,(R (R (R Z4846 u56 56) u76 76) u120 120),Z7801,Z1373⟩,⟨(R u44 Z2245 44),Z5243,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z5660 u56 56) u120 120),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4411 u56 56) u120 120),Z6939,(R u7 Z722 7)⟩,⟨Z1600,Z4924,Z1600,Z1600⟩,⟨Z2437,(R Z5341 u90 90),Z2437,Z2437⟩,⟨Z3472,Z5762,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z5869 u56 56) u120 120),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z4665,Z7199,(R Z964 u84 84)⟩,⟨(R u44 Z1835 44),(R Z5066 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2665,Z5465,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4030 u76 76),(R (R Z6762 u4 4) u68 68),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R Z4786 u76 76) u90 90),Z7549,(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z5161 u84 84) u107 107),Z2030,Z2030⟩,⟨(R u57 Z2935 57),Z5562,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4248,(R (R (R Z6847 u4 4) u28 28) u68 68),(R u44 Z550 44)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4865 u56 56) u76 76) u120 120),Z7852,(R (R Z1442 u84 84) u90 90)⟩,⟨(R u44 Z2261 44),Z5272,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3257,Z5688,Z3257,Z3257⟩⟩,⟨⟨Z770,Z4486,(R Z6995 u28 28),Z770⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z4947 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2489,(R (R Z5373 u90 90) u107 107),Z2489,Z2489⟩,⟨Z3530,(R Z5789 u107 107),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z6359,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z4700 u56 56) u120 120),Z7294,Z1044⟩,⟨Z1903,(R (R Z5087 u84 84) u90 90),Z1903,Z1903⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5485 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4083,(R (R Z6786 u4 4) u68 68),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z4802 u76 76),Z7621,(R Z1229 u84 84)⟩,⟨(R Z2082 u120 120),(R Z5182 u84 84),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2961 121),Z5598,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z646,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z6871 u4 4) u68 68),Z646⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4882 u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2328 110),Z5293,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3339,(R Z5719 u107 107),Z3339,Z3339⟩⟩,⟨⟨(R Z805 u76 76),(R Z4555 u107 107),Z7039,(R Z805 u76 76)⟩,⟨Z1712,Z4980,Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R (R Z5389 u90 90) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z5807 u107 107),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3874,(R (R Z6725 u4 4) u68 68),Z262⟩,⟨Z1075,(R Z4736 u76 76),Z7347,Z1075⟩,⟨(R Z1949 u46 46),(R Z5109 u84 84),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5504,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4128 u84 84) u90 90),(R (R Z6805 u4 4) u68 68),(R u65 Z427 65)⟩,⟨Z1296,(R Z4826 u76 76),(R Z7734 u28 28),Z1296⟩,⟨(R Z2161 u46 46),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3032 57),Z5631,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z683,Z4352,Z6908,Z683⟩,⟨Z1580,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1580,Z1580⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5316 u90 90),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3427,(R (R Z5744 u56 56) u120 120),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R Z4594 u107 107),Z7069,(R u65 Z851 65)⟩,⟨Z1753,Z5016,Z1753,Z1753⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3642,(R (R Z5825 u56 56) u120 120),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R (R Z5851 u56 56) u120 120),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z4639 u56 56) u120 120),Z7147,(R Z913 u84 84)⟩,⟨Z1814,(R (R Z5044 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2648,Z5449,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z305 7),(R Z3996 u76 76),(R (R Z6749 u4 4) u68 68),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z4764 u76 76) u84 84),Z7501,(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,(R Z5542 u107 107),Z2863,Z2863⟩⟩,⟨⟨Z496,(R Z4191 u90 90),(R (R Z6832 u4 4) u68 68),Z496⟩,⟨Z1377,(R (R Z4850 u76 76) u107 107),Z7820,Z1377⟩,⟨(R u44 Z2249 44),(R Z5259 u107 107),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z5669 u56 56) u120 120),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4431,Z6956,(R u71 Z736 71)⟩,⟨Z1604,Z4931,Z1604,Z1604⟩,⟨(R Z2450 u107 107),(R Z5352 u90 90),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3500,Z5767,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R (R Z6005 u4 4) u68 68),(R u1 Z40 1)⟩,⟨Z969,Z4671,(R Z7238 u28 28),Z969⟩,⟨Z1856,(R Z5072 u84 84),Z1856,Z1856⟩,⟨Z2670,Z5471,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R Z6766 u4 4) u68 68),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4790 u76 76) u90 90) u107 107),Z7587,(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),(R Z5165 u84 84),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2940 57),Z5576,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R Z4263 u90 90),(R (R Z6853 u4 4) u68 68),Z599⟩,⟨Z1447,(R (R Z4869 u76 76) u107 107),Z1447,Z1447⟩,⟨Z2295,(R Z5277 u107 107),Z2295,Z2295⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z5695 u56 56) u120 120),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z775,Z4516,Z7006,Z775⟩,⟨(R u1 Z1663 1),(R Z4951 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z5377 u90 90),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R (R Z5793 u56 56) u107 107) u120 120),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,Z6705,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R Z4712 u56 56) u120 120),Z7301,Z1051⟩,⟨Z1914,(R Z5092 u84 84),Z1914,Z1914⟩,⟨Z2719,Z5490,Z2719,Z2719⟩⟩,⟨⟨(R Z386 u68 68),Z4091,(R (R Z6791 u4 4) u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4806 u76 76),Z7626,(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),(R Z5189 u84 84),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5604,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z651,Z4327,(R (R Z6876 u4 4) u68 68),Z651⟩,⟨Z1553,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1553,Z1553⟩,⟨Z2336,Z5297,Z2336,Z2336⟩,⟨Z3378,(R Z5723 u107 107),Z3378,Z3378⟩⟩,⟨⟨(R Z809 u76 76),Z4564,Z7045,(R Z809 u76 76)⟩,⟨Z1724,(R (R Z4988 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2570,(R (R (R Z5394 u56 56) u90 90) u120 120),Z2570,Z2570⟩,⟨Z3596,(R (R (R Z5811 u56 56) u107 107) u120 120),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z269,Z3878,(R (R Z6731 u4 4) u68 68),Z269⟩,⟨Z1082,(R Z4741 u76 76),Z7367,Z1082⟩,⟨(R u110 Z1955 110),(R Z5116 u84 84),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2771 u125 125),Z5508,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z436,(R Z4147 u84 84),(R (R Z6809 u4 4) u68 68),Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4831 u76 76),(R Z7740 u28 28),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u110 Z2180 110),Z5211,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u121 Z3046 121),(R (R Z5640 u56 56) u120 120),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u110 Z691 110),Z4364,Z6919,(R u110 Z691 110)⟩,⟨Z1584,(R Z4906 u84 84),Z1584,Z1584⟩,⟨Z2403,(R Z5321 u90 90),Z2403,Z2403⟩,⟨Z3443,(R (R Z5750 u56 56) u120 120),Z3443,Z3443⟩⟩,⟨⟨Z859,(R Z4602 u107 107),Z7077,Z859⟩,⟨Z1758,Z5020,Z1758,Z1758⟩,⟨Z2613,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2613,Z2613⟩,⟨Z3649,Z5831,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R (R Z5857 u56 56) u120 120),(R u65 Z24 65)⟩,⟨Z917,Z4648,Z7161,Z917⟩,⟨Z1818,(R (R Z5054 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2656,(R Z5455 u107 107),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),(R Z4012 u76 76),(R (R Z6753 u4 4) u68 68),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z4771 u76 76),Z7515,(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z5153 u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,Z5547,Z2868,Z2868⟩⟩,⟨⟨Z515,Z4216,(R (R Z6838 u4 4) u68 68),Z515⟩,⟨Z1388,(R Z4855 u76 76),Z7826,Z1388⟩,⟨(R u44 Z2253 44),Z5264,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3211,(R Z5675 u107 107),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z745 71),Z4448,Z6973,(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4939 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R (R Z5360 u56 56) u90 90) u120 120),Z2454,Z2454⟩,⟨Z3509,(R (R Z5780 u56 56) u120 120),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z6111,(R u65 Z66 65)⟩,⟨Z983,(R (R Z4681 u56 56) u120 120),(R Z7248 u28 28),Z983⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5077 u84 84) u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2680,(R Z5475 u107 107),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z336 7),(R Z4060 u90 90),(R (R Z6772 u4 4) u68 68),(R u7 Z336 7)⟩,⟨Z1193,(R (R Z4794 u76 76) u90 90),(R Z7595 u28 28),Z1193⟩,⟨Z2067,(R Z5171 u84 84),Z2067,Z2067⟩,⟨(R u57 Z2944 57),Z5583,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z623,(R Z4276 u90 90),(R (R Z6860 u4 4) u68 68),Z623⟩,⟨(R Z1470 u30 30),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2316 u46 46),(R Z5281 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3321,(R (R Z5706 u56 56) u120 120),Z3321,Z3321⟩⟩,⟨⟨Z780,Z4527,Z7021,Z780⟩,⟨(R u65 Z1694 65),Z4959,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),(R Z5381 u90 90),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,(R Z5798 u107 107),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R (R Z6716 u4 4) u68 68),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z4722 u56 56) u120 120),Z7326,Z1058⟩,⟨Z1922,(R Z5098 u84 84),Z1922,Z1922⟩,⟨Z2741,Z5494,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z396 1),Z4100,(R (R (R Z6796 u4 4) u28 28) u68 68),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z7643 u28 28),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),(R Z5193 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z5609,Z3018,Z3018⟩⟩,⟨⟨Z657,(R Z4334 u107 107),Z6887,Z657⟩,⟨Z1559,(R Z4890 u76 76),Z1559,Z1559⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5302,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3386,Z5734,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4576,Z7054,(R u1 Z823 1)⟩,⟨Z1734,(R Z5003 u107 107),Z1734,Z1734⟩,⟨Z2584,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2584,Z2584⟩,⟨Z3613,(R (R (R Z5815 u56 56) u107 107) u120 120),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z287,Z3882,(R (R Z6735 u4 4) u68 68),Z287⟩,⟨(R Z1098 u30 30),(R Z4745 u76 76),Z7408,(R Z1098 u30 30)⟩,⟨(R u110 Z1965 110),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u62 Z2789 62),Z5516,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z453,(R (R Z4154 u84 84) u107 107),(R (R Z6813 u4 4) u68 68),Z453⟩,⟨Z1360,(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7760 u28 28),Z1360⟩,⟨(R u44 Z2195 44),Z5216,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u121 Z3059 121),(R (R Z5647 u56 56) u120 120),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,Z4384,Z6925,Z705⟩,⟨Z1589,(R (R Z4912 u84 84) u107 107),Z1589,Z1589⟩,⟨Z2412,(R Z5329 u90 90),Z2412,Z2412⟩,⟨Z3451,(R Z5754 u107 107),Z3451,Z3451⟩⟩,⟨⟨Z873,(R (R (R Z4610 u56 56) u107 107) u120 120),Z7086,Z873⟩,⟨Z1762,(R Z5024 u107 107),Z1762,Z1762⟩,⟨Z2626,Z5426,Z2626,Z2626⟩,⟨Z3670,(R (R Z5835 u56 56) u120 120),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3752,(R (R Z5863 u56 56) u120 120),(R u65 Z28 65)⟩,⟨Z940,Z4660,Z7172,Z940⟩,⟨(R u44 Z1823 44),(R Z5060 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2661,Z5460,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),(R Z4020 u76 76),(R (R Z6757 u4 4) u68 68),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4777 u76 76),(R Z7528 u28 28),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R (R Z5157 u84 84) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2874 u120 120),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4240,(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R Z543 u76 76) u107 107)⟩,⟨Z1392,(R Z4860 u76 76),Z7841,Z1392⟩,⟨(R u44 Z2257 44),(R Z5268 u107 107),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3234 u64 64),(R Z5679 u107 107),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4467,Z6979,(R u71 Z751 71)⟩,⟨Z1638,(R (R Z4943 u90 90) u107 107),Z1638,Z1638⟩,⟨(R u44 Z2472 44),(R Z5367 u90 90),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3519,Z5785,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,Z6245,(R u65 Z70 65)⟩,⟨Z1023,Z4691,(R Z7256 u28 28),Z1023⟩,⟨Z1879,(R (R Z5081 u84 84) u90 90),Z1879,Z1879⟩,⟨Z2694,(R Z5479 u107 107),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z343 7),Z4068,(R (R Z6780 u4 4) u68 68),(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),(R (R Z4798 u76 76) u90 90),Z7604,(R Z1206 u56 56)⟩,⟨Z2078,(R Z5176 u84 84),Z2078,Z2078⟩,⟨(R u57 Z2948 57),Z5588,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z635,(R Z4284 u90 90),(R (R Z6866 u4 4) u68 68),Z635⟩,⟨Z1485,(R Z4877 u76 76),Z1485,Z1485⟩,⟨Z2321,Z5285,Z2321,Z2321⟩,⟨Z3327,Z5713,Z3327,Z3327⟩⟩,⟨⟨Z794,(R (R Z4543 u56 56) u120 120),Z7035,Z794⟩,⟨(R u65 Z1701 65),(R Z4970 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R Z5385 u90 90) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z5802 u107 107),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R (R Z6720 u4 4) u68 68),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R Z4728 u56 56) u120 120),Z7335,Z1070⟩,⟨Z1928,(R Z5102 u84 84),Z1928,Z1928⟩,⟨Z2757,(R (R Z5500 u56 56) u120 120),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4111 u56 56) u120 120),(R (R Z6800 u4 4) u68 68),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z4820 u76 76),(R Z7688 u28 28),(R u121 Z1277 121)⟩,⟨Z2136,(R (R Z5199 u90 90) u107 107),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4340,Z6895,(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1566,Z1566⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5309,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3417,Z5739,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),Z4584,Z7063,(R u65 Z843 65)⟩,⟨Z1746,(R Z5012 u107 107),Z1746,Z1746⟩,⟨Z2590,(R Z5406 u90 90),Z2590,Z2590⟩,⟨Z3618,Z5819,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z293,Z3966,(R (R Z6740 u4 4) u68 68),Z293⟩,⟨Z1105,(R Z4749 u76 76),(R Z7450 u28 28),Z1105⟩,⟨(R u7 Z1981 7),(R Z5128 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z5531,Z2836,Z2836⟩⟩,⟨⟨Z462,(R Z4168 u84 84),(R (R Z6818 u4 4) u68 68),Z462⟩,⟨Z1368,(R (R Z4840 u76 76) u107 107),Z7780,Z1368⟩,⟨Z2204,(R (R Z5232 u56 56) u120 120),Z2204,Z2204⟩,⟨Z3106,Z5653,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z714 7),Z4396,Z6931,(R u7 Z714 7)⟩,⟨Z1594,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1594,Z1594⟩,⟨Z2429,(R Z5334 u90 90),Z2429,Z2429⟩,⟨Z3456,(R (R (R Z5758 u56 56) u107 107) u120 120),Z3456,Z3456⟩⟩,⟨⟨Z881,(R Z4617 u107 107),Z7093,Z881⟩,⟨Z1773,Z5029,Z1773,Z1773⟩,⟨Z2637,Z5432,Z2637,Z2637⟩,⟨Z3690,Z5842,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R (R Z5847 u56 56) u120 120),(R u1 Z15 1)⟩,⟨Z909,Z4627,Z7144,Z909⟩,⟨Z1792,(R (R Z5039 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2645,Z5443,Z2645,Z2645⟩⟩,⟨⟨Z298,(R (R Z3988 u76 76) u90 90),(R (R Z6746 u4 4) u68 68),Z298⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4758 u76 76) u84 84),Z7490,(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5142 u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u56 56),Z5536,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R Z490 u76 76) u90 90)⟩,⟨Z1374,(R Z4847 u76 76),Z7810,Z1374⟩,⟨(R u44 Z2246 44),(R (R Z5244 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z5663 u107 107),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4412 u56 56) u120 120),Z6940,(R u7 Z723 7)⟩,⟨Z1601,Z4926,Z1601,Z1601⟩,⟨Z2443,(R Z5346 u90 90),Z2443,Z2443⟩,⟨Z3473,Z5763,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R (R Z5870 u56 56) u120 120),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z4667,Z7204,(R Z966 u84 84)⟩,⟨Z1845,(R Z5067 u84 84),Z1845,Z1845⟩,⟨Z2666,Z5466,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z4032 u76 76),(R (R Z6763 u4 4) u68 68),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R Z4787 u76 76) u90 90),Z7558,(R u71 Z1167 71)⟩,⟨Z2032,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z2032,Z2032⟩,⟨(R u57 Z2936 57),Z5565,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4252,(R (R Z6849 u4 4) u68 68),(R u44 Z553 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4866 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2262 44),Z5273,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z5690 u56 56) u120 120),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z771,(R (R Z4502 u56 56) u120 120),(R Z6998 u28 28),Z771⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z4948 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u110 Z2495 110),(R Z5374 u90 90),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3531,(R Z5790 u107 107),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R Z6363 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z4704,Z7295,Z1046⟩,⟨Z1905,(R Z5088 u84 84),Z1905,Z1905⟩,⟨(R (R Z2715 u84 84) u120 120),Z5486,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4084,(R (R Z6787 u4 4) u68 68),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4803 u76 76),Z7622,(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,(R (R (R Z5184 u56 56) u84 84) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z5599 u107 107),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z6872 u4 4) u68 68),Z647⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4883 u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2330 110),Z5294,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3341,(R Z5720 u107 107),Z3341,Z3341⟩⟩,⟨⟨(R Z806 u76 76),(R Z4556 u107 107),Z7040,(R Z806 u76 76)⟩,⟨Z1718,(R Z4982 u107 107),Z1718,Z1718⟩,⟨(R u121 Z2551 121),(R Z5390 u90 90),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,(R (R (R Z5808 u56 56) u107 107) u120 120),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z265,Z3875,(R (R Z6726 u4 4) u68 68),Z265⟩,⟨Z1076,(R Z4737 u76 76),(R Z7353 u28 28),Z1076⟩,⟨Z1951,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1951,Z1951⟩,⟨(R (R Z2767 u118 118) u125 125),Z5505,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4136 u84 84),(R (R Z6806 u4 4) u68 68),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4827 u76 76),(R Z7735 u28 28),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u110 Z2167 110),(R Z5206 u90 90),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 Z3033 57),Z5632,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u110 Z685 110),Z4356,Z6911,(R u110 Z685 110)⟩,⟨Z1581,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1581,Z1581⟩,⟨(R u110 Z2396 110),(R Z5317 u90 90),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3428,(R (R Z5747 u56 56) u120 120),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),(R Z4595 u107 107),Z7071,(R u65 Z853 65)⟩,⟨Z1754,Z5017,Z1754,Z1754⟩,⟨(R Z2610 u122 122),(R Z5413 u90 90),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3644,Z5827,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,Z5852,(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4640 u56 56) u120 120),Z7149,(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5046,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2649,(R (R Z5451 u56 56) u120 120),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),(R Z3999 u76 76),(R (R Z6750 u4 4) u68 68),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z7507,(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5149 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z5543,Z2864,Z2864⟩⟩,⟨⟨Z499,Z4195,(R (R Z6833 u4 4) u68 68),Z499⟩,⟨Z1379,(R Z4852 u76 76),Z7821,Z1379⟩,⟨(R u44 Z2250 44),Z5260,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5671,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4435 u107 107),Z6965,(R u71 Z739 71)⟩,⟨Z1605,Z4932,Z1605,Z1605⟩,⟨Z2451,(R Z5353 u90 90),Z2451,Z2451⟩,⟨Z3501,(R (R Z5771 u56 56) u120 120),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R (R Z6007 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z971,Z4672,Z7241,Z971⟩,⟨(R Z1865 u108 108),(R (R Z5073 u84 84) u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2674,Z5472,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),(R Z4045 u76 76),(R (R Z6767 u4 4) u68 68),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z4791 u76 76) u90 90),(R Z7590 u28 28),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R Z5168 u84 84),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2941 57),(R (R Z5578 u56 56) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4264 u90 90),(R (R Z6856 u4 4) u68 68),Z609⟩,⟨Z1461,(R (R Z4870 u76 76) u107 107),Z1461,Z1461⟩,⟨Z2306,(R Z5278 u107 107),Z2306,Z2306⟩,⟨(R Z3263 u125 125),(R (R Z5699 u56 56) u120 120),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z777,(R Z4520 u107 107),Z7011,Z777⟩,⟨(R u1 Z1672 1),Z4956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z5378 u90 90),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z5795 u107 107),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3837,(R (R Z6713 u4 4) u68 68),Z194⟩,⟨Z1053,Z4716,Z7302,Z1053⟩,⟨Z1919,(R (R Z5093 u84 84) u107 107),Z1919,Z1919⟩,⟨Z2731,(R (R Z5491 u56 56) u120 120),Z2731,Z2731⟩⟩,⟨⟨Z387,Z4092,(R (R Z6793 u4 4) u68 68),Z387⟩,⟨Z1235,(R Z4807 u76 76),Z7630,Z1235⟩,⟨(R u57 Z2095 57),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z5605 u56 56) u120 120),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z652,Z4330,(R (R Z6882 u4 4) u68 68),Z652⟩,⟨Z1554,(R Z4887 u76 76),Z1554,Z1554⟩,⟨Z2339,Z5299,Z2339,Z2339⟩,⟨Z3382,(R Z5724 u107 107),Z3382,Z3382⟩⟩,⟨⟨(R Z810 u76 76),Z4567,Z7046,(R Z810 u76 76)⟩,⟨Z1726,Z4991,Z1726,Z1726⟩,⟨Z2579,(R Z5395 u90 90),Z2579,Z2579⟩,⟨Z3608,(R Z5812 u107 107),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z270,Z3879,(R (R Z6732 u4 4) u68 68),Z270⟩,⟨Z1086,(R (R Z4742 u76 76) u107 107),Z7385,Z1086⟩,⟨Z1957,(R Z5117 u84 84),Z1957,Z1957⟩,⟨(R u62 Z2777 62),Z5509,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z440,(R Z4150 u84 84),(R (R Z6810 u4 4) u68 68),Z440⟩,⟨Z1341,(R Z4832 u76 76),(R Z7751 u28 28),Z1341⟩,⟨(R (R Z2186 u108 108) u122 122),Z5212,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3048 121),Z5642,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u110 Z693 110),Z4376,Z6920,(R u110 Z693 110)⟩,⟨Z1585,(R Z4908 u84 84),Z1585,Z1585⟩,⟨Z2404,(R (R (R Z5324 u56 56) u90 90) u120 120),Z2404,Z2404⟩,⟨Z3445,(R (R Z5751 u56 56) u120 120),Z3445,Z3445⟩⟩,⟨⟨Z864,(R Z4604 u107 107),Z7082,Z864⟩,⟨Z1759,(R Z5021 u107 107),Z1759,Z1759⟩,⟨Z2619,(R Z5417 u90 90),Z2619,Z2619⟩,⟨Z3651,(R (R Z5832 u56 56) u120 120),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,Z5859,(R u65 Z25 65)⟩,⟨Z921,Z4651,Z7162,Z921⟩,⟨Z1819,(R (R Z5055 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2657,Z5457,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4014 u76 76) u107 107),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z4773 u76 76),Z7517,(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,(R (R Z5548 u56 56) u120 120),Z2869,Z2869⟩⟩,⟨⟨Z519,(R Z4220 u107 107),(R (R (R Z6839 u4 4) u28 28) u68 68),Z519⟩,⟨Z1389,(R (R (R Z4856 u56 56) u76 76) u120 120),Z7830,Z1389⟩,⟨(R u44 Z2254 44),(R (R Z5265 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3231,(R Z5676 u107 107),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),Z4452,Z6975,(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4940 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),(R Z5363 u90 90),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3510,Z5781,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,Z6127,(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R (R Z4683 u56 56) u120 120),(R Z7251 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5078 u84 84) u90 90),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2681,(R Z5476 u107 107),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),Z4063,(R (R Z6773 u4 4) u68 68),(R u7 Z337 7)⟩,⟨Z1199,(R (R Z4795 u76 76) u90 90),(R Z7596 u28 28),Z1199⟩,⟨Z2069,(R Z5172 u84 84),Z2069,Z2069⟩,⟨(R u57 Z2945 57),(R (R Z5584 u56 56) u120 120),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z625,(R (R Z4279 u90 90) u107 107),(R (R Z6861 u4 4) u68 68),Z625⟩,⟨(R Z1471 u30 30),(R (R Z4874 u76 76) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2318 u46 46),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3323,(R Z5708 u107 107),Z3323,Z3323⟩⟩,⟨⟨Z782,Z4528,Z7022,Z782⟩,⟨(R u65 Z1695 65),(R (R Z4963 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z5382 u90 90) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R (R (R Z5799 u56 56) u107 107) u120 120),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R (R Z6717 u4 4) u68 68),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R (R Z4723 u56 56) u120 120),Z7332,Z1060⟩,⟨Z1923,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1923,Z1923⟩,⟨Z2743,Z5495,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z398 1),Z4104,(R (R Z6797 u4 4) u68 68),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z4811 u76 76),(R Z7646 u28 28),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z5195 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R (R Z5614 u56 56) u120 120),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z663,(R Z4335 u107 107),Z6888,Z663⟩,⟨Z1560,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1560,Z1560⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z5304 u56 56) u120 120),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3388,(R (R Z5735 u56 56) u120 120),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4578 u56 56) u120 120),Z7055,(R u1 Z825 1)⟩,⟨Z1740,Z5005,Z1740,Z1740⟩,⟨Z2585,(R Z5401 u90 90),Z2585,Z2585⟩,⟨Z3614,(R Z5816 u107 107),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z289,Z3884,(R (R Z6737 u4 4) u68 68),Z289⟩,⟨(R Z1100 u30 30),(R Z4746 u76 76),(R Z7413 u28 28),(R Z1100 u30 30)⟩,⟨(R u110 Z1968 110),(R Z5125 u84 84),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u62 Z2790 62),(R (R Z5518 u56 56) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z456,(R (R Z4155 u84 84) u107 107),(R (R Z6815 u4 4) u68 68),Z456⟩,⟨(R Z1363 u28 28),(R Z4837 u76 76),(R Z7766 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2196 44),(R (R Z5219 u56 56) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3069 u107 107),Z5649,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4387 u107 107),Z6926,(R u7 Z707 7)⟩,⟨Z1590,(R Z4913 u84 84),Z1590,Z1590⟩,⟨Z2413,(R Z5330 u90 90),Z2413,Z2413⟩,⟨Z3452,(R Z5755 u107 107),Z3452,Z3452⟩⟩,⟨⟨Z875,(R (R (R Z4611 u56 56) u107 107) u120 120),Z7088,Z875⟩,⟨Z1763,(R Z5025 u107 107),Z1763,Z1763⟩,⟨Z2632,(R (R Z5428 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3675,(R (R Z5836 u56 56) u120 120),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3753,(R (R Z5866 u56 56) u120 120),(R u65 Z29 65)⟩,⟨Z943,(R (R Z4662 u56 56) u120 120),(R Z7178 u28 28),Z943⟩,⟨(R u44 Z1826 44),(R Z5062 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2662,(R (R Z5461 u56 56) u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),(R Z4022 u76 76),(R (R Z6758 u4 4) u68 68),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4778 u76 76),(R Z7529 u28 28),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R (R Z5158 u84 84) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2875 u120 120),(R Z5558 u107 107),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4241 u56 56) u120 120),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z544 u76 76) u107 107)⟩,⟨Z1393,(R Z4862 u76 76),Z7842,Z1393⟩,⟨(R u44 Z2258 44),Z5269,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3235 u64 64),Z5680,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z758,Z4474,Z6981,Z758⟩,⟨Z1640,(R Z4944 u90 90),Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5369 u90 90),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3521,(R (R Z5786 u56 56) u120 120),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,Z6271,(R u65 Z71 65)⟩,⟨Z1032,Z4692,Z7258,Z1032⟩,⟨Z1893,(R (R Z5082 u84 84) u90 90),Z1893,Z1893⟩,⟨Z2695,(R Z5480 u107 107),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z344 7),Z4071,(R (R Z6782 u4 4) u68 68),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),(R Z4799 u76 76),Z7612,(R Z1207 u56 56)⟩,⟨(R Z2079 u120 120),(R Z5178 u84 84),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2955 121),(R Z5589 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z637,(R Z4291 u90 90),(R (R Z6867 u4 4) u68 68),Z637⟩,⟨Z1487,(R Z4878 u76 76),Z1487,Z1487⟩,⟨(R u110 Z2323 110),(R (R Z5289 u56 56) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3328,(R (R Z5714 u56 56) u120 120),Z3328,Z3328⟩⟩,⟨⟨Z798,(R (R Z4544 u56 56) u120 120),Z7036,Z798⟩,⟨(R u65 Z1703 65),Z4971,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),(R (R Z5386 u90 90) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,(R Z5803 u107 107),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R (R Z6722 u4 4) u68 68),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R (R Z4733 u76 76) u84 84),Z7336,Z1072⟩,⟨Z1931,(R Z5105 u84 84),Z1931,Z1931⟩,⟨Z2758,Z5501,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4112 u56 56) u120 120),(R (R Z6801 u4 4) u68 68),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z4822 u76 76),(R Z7690 u28 28),(R u121 Z1279 121)⟩,⟨(R u44 Z2138 44),(R Z5201 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 Z3029 57),(R Z5624 u107 107),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4343,Z6896,(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,(R Z4897 u76 76),Z1574,Z1574⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z5310 u56 56) u120 120),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3422,(R (R Z5740 u56 56) u120 120),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z4587,Z7066,(R u65 Z845 65)⟩,⟨Z1750,Z5013,Z1750,Z1750⟩,⟨Z2596,(R Z5407 u90 90),Z2596,Z2596⟩,⟨Z3619,(R (R Z5820 u56 56) u120 120),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z294,(R Z3976 u76 76),(R (R Z6741 u4 4) u68 68),Z294⟩,⟨Z1108,(R Z4750 u76 76),(R Z7451 u28 28),Z1108⟩,⟨(R u7 Z1984 7),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z5532,Z2839,Z2839⟩⟩,⟨⟨Z484,(R Z4172 u84 84),(R (R Z6820 u4 4) u68 68),Z484⟩,⟨Z1369,(R Z4841 u76 76),Z7781,Z1369⟩,⟨Z2207,Z5234,Z2207,Z2207⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z5654 u107 107),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4399,Z6932,(R u7 Z716 7)⟩,⟨Z1595,(R Z4919 u84 84),Z1595,Z1595⟩,⟨Z2430,(R Z5336 u90 90),Z2430,Z2430⟩,⟨Z3458,(R Z5759 u107 107),Z3458,Z3458⟩⟩,⟨⟨Z882,(R Z4619 u107 107),Z7122,Z882⟩,⟨Z1782,Z5035,Z1782,Z1782⟩,⟨Z2640,(R Z5434 u107 107),Z2640,Z2640⟩,⟨Z3691,Z5843,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32450 ok32450)
