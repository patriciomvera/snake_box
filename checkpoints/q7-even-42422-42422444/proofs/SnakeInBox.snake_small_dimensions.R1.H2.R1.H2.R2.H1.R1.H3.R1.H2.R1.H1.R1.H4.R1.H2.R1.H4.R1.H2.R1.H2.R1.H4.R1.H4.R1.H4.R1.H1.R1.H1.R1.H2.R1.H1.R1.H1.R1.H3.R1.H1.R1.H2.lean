import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19247 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131955086458956) (lf 155653) (lf 155653)) (node (lf 4362575931) (lf 6979928084) (lf 4362575931) (lf 4362575931)) (lf 135255434215590) (lf 102265050841116)) (node (node (lf 12215050386) (lf 1130485979237498892) (lf 12215050386) (lf 12215050386)) (node (lf 56630687899719) (lf 104465953521726) (lf 56630687899719) (lf 56630687899719)) (lf 991349) (lf 117661166649416)) (node (node (lf 123158188531868) (lf 16844931142) (lf 123158188531868) (lf 123158188531868)) (lf 118761551708356) (lf 3227927) (lf 8265105209906579554348)) (node (node (lf 1062944631225090188) (lf 720652908340871180) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510321749) (lf 3441003) (lf 7822338327135587500096))) (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (node (lf 12819316918) (lf 82470351978518) (lf 12819316918) (lf 12819316918)) (lf 7449698347) (lf 7896161312436369653788)) (node (node (lf 50029725442067) (lf 1130493676490096662) (lf 50029725442067) (lf 50029725442067)) (node (lf 14564270217) (lf 972885278631592004) (lf 14564270217) (lf 14564270217)) (lf 2039929) (lf 136353669906516)) (node (node (lf 15235113123) (lf 855758700151996424) (lf 15235113123) (lf 15235113123)) (lf 48934106603593) (lf 3359031) (lf 105565330604086)) (node (node (lf 132504104607917) (lf 7231817308207136849932) (lf 132504104607917) (lf 132504104607917)) (lf 53332690034775) (lf 3424633) (lf 123158187999296))) (node (node (node (lf 42334217805837) (lf 136354072559706) (lf 42334217805837) (lf 42334217805837)) (node (lf 1153027620231119008) (lf 882793494874718240) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175177933) (lf 100067101294636)) (node (node (lf 15944730714125) (lf 137999044657178) (lf 15944730714125) (lf 15944730714125)) (lf 1843405) (lf 892989) (lf 136354877866086)) (node (node (lf 15436406946) (lf 5903651732698609958920) (lf 15436406946) (lf 15436406946)) (lf 8120901705) (lf 3342663) (lf 117659958689846)) (node (node (lf 12416606373) (lf 972854492306014220) (lf 12416606373) (lf 12416606373)) (lf 6913040483) (lf 100066027552796) (lf 8265123239698251857992))) (node (node (node (lf 2214731785) (lf 1130488177992351752) (lf 2214731785) (lf 2214731785)) (node (lf 125907840311491) (lf 7969786166841337839658) (lf 125907840311491) (lf 125907840311491)) (lf 140753663525040) (lf 131953610063926)) (node (node (lf 2080595991) (lf 137999850127398) (lf 2080595991) (lf 2080595991)) (lf 14295916739) (lf 1157561459784024256) (lf 8265006130714777223212)) (node (node (lf 24741897609229) (lf 855758702299824136) (lf 24741897609229) (lf 24741897609229)) (lf 51133398212635) (lf 3539291) (lf 109963645616186)) (node (node (lf 9076653869361651925158) (lf 882793492458504212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 130307497681061) (lf 7084324429206577840156) (lf 8412670172889455689804)))) (node (node (node (node (lf 548899) (lf 8855401042256591503444) (lf 548899) (lf 548899)) (node (lf 4362575901) (lf 7010456384819777716246) (lf 4362575901) (lf 4362575901)) (lf 135255434215590) (lf 8265006121918684200988)) (node (node (lf 2214780949) (lf 137998105296908) (lf 2214780949) (lf 2214780949)) (node (lf 48933166964805) (lf 882809987549134910) (lf 48933166964805) (lf 48933166964805)) (lf 8121147495) (lf 126457259802696)) (node (node (lf 2617548835) (lf 16845226058) (lf 2617548835) (lf 2617548835)) (lf 48934106488855) (lf 3293467) (lf 8855419034664868462636)) (node (node (lf 4228259887) (lf 792710503452540940) (lf 4228259887) (lf 4228259887)) (lf 6241820701) (lf 3375473) (lf 112163071557696))) (node (node (node (lf 13221601413) (lf 8855446079352376918102) (lf 13221601413) (lf 13221601413)) (node (lf 1441187619047702576) (lf 7231844337501482516506) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1941613) (lf 8265105201110486532124)) (node (node (lf 120407060603027) (lf 138001058545686) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 118754235842630) (lf 1679437) (lf 1679437)) (lf 1693419988130267224) (lf 136353804124246)) (node (node (lf 125905692565667) (lf 74773770174472) (lf 125905692565667) (lf 125905692565667)) (lf 6510288983) (lf 3277119) (lf 109963377180726)) (node (node (lf 131954281685164) (lf 7010483400919983849484) (lf 131954281685164) (lf 131954281685164)) (lf 12986944728738600517664) (lf 3539321) (lf 136352327729216))) (node (node (node (lf 112710479093893) (lf 136354475212896) (lf 112710479093893) (lf 112710479093893)) (node (lf 5033746499) (lf 972865487422292000) (lf 5033746499) (lf 5033746499)) (lf 15906480301) (lf 112161729380396)) (node (node (lf 85837127663781805736280084) (lf 792721503199559712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1974497) (lf 2056429) (lf 2031736)) (node (node (lf 10994520702001000833058) (lf 720650711867850760) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 136904298930391) (lf 3490125) (lf 125356540198966)) (node (node (lf 1507492) (lf 855766396733407252) (lf 1507492) (lf 1507492)) (lf 15369789635) (lf 112160655638556) (lf 8486529204579442917448))) (node (node (node (lf 1812127763) (lf 1130496974085505032) (lf 1812127763) (lf 1812127763)) (node (lf 125908377215173) (lf 855777395071238186) (lf 125908377215173) (lf 125908377215173)) (lf 13651122103079349665842) (lf 109963645616186)) (node (node (lf 6375596055) (lf 138000118366250) (lf 6375596055) (lf 6375596055)) (lf 14430134419) (lf 3318163) (lf 105564659515436)) (node (node (lf 90673421238059478307651620) (lf 7969876220142187741192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12765570287955625000986) (lf 3440993) (lf 8265105217603160948794)) (node (node (lf 12953526455) (lf 96764002959380) (lf 12953526455) (lf 12953526455)) (lf 129757741858980) (lf 8412490002516081475612) (lf 8412679180088710447180)))) (node (node (node (node (lf 1597573) (lf 8855419056655101018196) (lf 1597573) (lf 1597573)) (node (lf 96111964126363120197550110) (lf 720658410730946582) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66528037642343) (lf 7896107269240841109532)) (node (node (lf 5972959255) (lf 137999849668628) (lf 5972959255) (lf 5972959255)) (node (lf 48933166964745) (lf 104460987187262) (lf 48933166964745) (lf 48933166964745)) (lf 7986667575) (lf 116561923440716)) (node (node (lf 11208532131) (lf 5682227753418909384712) (lf 11208532131) (lf 11208532131)) (lf 135804250415255) (lf 3227943) (lf 125355869110316)) (node (node (lf 4228243495) (lf 76970511728652) (lf 4228243495) (lf 4228243495)) (lf 14832853149) (lf 3482023) (lf 8043744292016778559552))) (node (node (node (lf 1188989885118226436) (lf 125358687682646) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 106115691389105) (lf 972862188887408666) (lf 106115691389105) (lf 106115691389105)) (lf 892973) (lf 8412697168098940895260)) (node (node (lf 119857237680274) (lf 137998776516630) (lf 119857237680274) (lf 119857237680274)) (node (lf 14832738501) (lf 118754235891800) (lf 14832738501) (lf 14832738501)) (lf 141303956054201) (lf 126458870415456)) (node (node (lf 125905692565637) (lf 6493929528659879837704) (lf 125905692565637) (lf 125905692565637)) (lf 66526963769429) (lf 3440961) (lf 112162400469046)) (node (node (lf 1532083) (lf 7969732107153134878732) (lf 1532083) (lf 1532083)) (lf 123709890961569) (lf 3391869) (lf 112163608428616))) (node (node (node (lf 112161729912964) (lf 131956697071716) (lf 112161729912964) (lf 112161729912964)) (node (lf 1613893) (lf 7969786163542802956324) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 136350985551916)) (node (node (lf 87971467575436) (lf 137999447310368) (lf 87971467575436) (lf 87971467575436)) (lf 16175079625) (lf 1941725) (lf 8412553061706957799468)) (node (node (lf 12483657899) (lf 7969759126551875895304) (lf 12483657899) (lf 12483657899)) (lf 136903762026697) (lf 3490133) (lf 7822284280641524072506)) (node (node (lf 65425170161703) (lf 82470351585300) (lf 65425170161703) (lf 65425170161703)) (lf 1035953273856082082) (lf 123155772080156) (lf 8855473093253559795784))) (node (node (node (lf 12013756563) (lf 1130511267736879112) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 101166881767472) (lf 117111747289221) (lf 117111747289221)) (lf 2023603) (lf 112163071557696)) (node (node (lf 4362346525) (lf 138000521052208) (lf 4362346525) (lf 4362346525)) (lf 48933972254741) (lf 3260685) (lf 7822338316140471222316)) (node (node (lf 95119232770189) (lf 972852292208902152) (lf 95119232770189) (lf 95119232770189)) (lf 137453719216282) (lf 3391845) (lf 123157785346106)) (node (node (lf 1531963) (lf 104459913379860) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 7896026204447548293148) (lf 8855419052257054507084)))) (node (node (node (node (lf 106663500726404) (lf 123159530176596) (lf 106663500726404) (lf 106663500726404)) (node (lf 106115691405495) (lf 882787995034877974) (lf 106115691405495) (lf 106115691405495)) (lf 62129454227529) (lf 8265060165114212745244)) (node (node (lf 5972860937) (lf 138001460477972) (lf 5972860937) (lf 5972860937)) (node (lf 57729259970569) (lf 104460987465790) (lf 57729259970569) (lf 57729259970569)) (lf 16577781975) (lf 123159530176596)) (node (node (lf 11476983971) (lf 720650709317615624) (lf 11476983971) (lf 11476983971)) (lf 1108004270019068054) (lf 3457325) (lf 136350985551916)) (node (node (lf 62126769446957) (lf 76972793430028) (lf 62126769446957) (lf 62126769446957)) (lf 14832804045) (lf 3506547) (lf 117660629778496))) (node (node (node (lf 13422895236) (lf 123159932829786) (lf 13422895236) (lf 13422895236)) (node (lf 106115288670369) (lf 7969849211738563002400) (lf 106115288670369) (lf 106115288670369)) (lf 7315693645) (lf 123155772080156)) (node (node (lf 1286173) (lf 1130500273828397082) (lf 1286173) (lf 1286173)) (lf 15906480269) (lf 136905708208312) (lf 131956697071716)) (node (node (lf 1324114368627269666) (lf 675614715594063880) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 8120901717) (lf 3162439) (lf 8265105215404137693238)) (node (node (lf 12282388643) (lf 7969786150348663422988) (lf 12282388643) (lf 12282388643)) (lf 141302345441441) (lf 3506557) (lf 116561655005256))) (node (node (node (lf 385055) (lf 136355548954736) (lf 385055) (lf 385055)) (node (lf 55531042086981) (lf 972867686445547556) (lf 55531042086981) (lf 55531042086981)) (lf 1657386792662171696) (lf 116560447045686)) (node (node (lf 2214846491) (lf 137999716040740) (lf 2214846491) (lf 2214846491)) (lf 6107603027) (lf 17249018049) (lf 7379562415175108132908)) (node (node (lf 26941055131685) (lf 972878683709308936) (lf 26941055131685) (lf 26941055131685)) (lf 1117012018962530504) (lf 3359067) (lf 8855301948771138011194)) (node (node (lf 101717107859607) (lf 972862187813158932) (lf 101717107859607) (lf 101717107859607)) (lf 107598678076773038304280612) (lf 136349911810076) (lf 131954818023496))) (node (node (node (lf 1237015) (lf 137997836861448) (lf 1237015) (lf 1237015)) (node (lf 7822338331541218279556) (lf 972874283515314224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1859795) (lf 136352327729216)) (node (node (lf 6510092321) (lf 16845832302) (lf 6510092321) (lf 6510092321)) (lf 119311307530437) (lf 3244303) (lf 8855355984270085161004)) (node (node (lf 130304007577741) (lf 74773770780680) (lf 130304007577741) (lf 130304007577741)) (lf 6510321755) (lf 3359079) (lf 7822320312737077985344)) (node (node (lf 11584834534455804051498) (lf 107759119400980) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 65428391780391) (lf 7822257242551085383708) (lf 123158993305676))))) (node (node (node (node (node (lf 286725) (lf 136353133035596) (lf 286725) (lf 286725)) (node (lf 4094124077) (lf 118754235842580) (lf 4094124077) (lf 4094124077)) (lf 15503999142) (lf 7527136358968959959068)) (node (node (lf 14362534034) (lf 1130488178260787212) (lf 14362534034) (lf 14362534034)) (node (lf 1468229558448218178) (lf 118759604682840) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 958565) (lf 119860189937736)) (node (node (lf 15033958561) (lf 16845226054) (lf 15033958561) (lf 15033958561)) (lf 120960574963908) (lf 3277079) (lf 8412679162496524402732)) (node (node (lf 1062946280693858444) (lf 738667307118788620) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510321741) (lf 3457387) (lf 7896125303430559924288))) (node (node (node (lf 11074084997) (lf 8265123247394833252438) (lf 11074084997) (lf 11074084997)) (node (lf 1581121) (lf 82470754631702) (lf 1581121) (lf 1581121)) (lf 1630363545496207434) (lf 8412670146501176623132)) (node (node (lf 50031738724379) (lf 1130494776001740822) (lf 50031738724379) (lf 50031738724379)) (node (lf 118760746287240) (lf 107759119614020) (lf 118760746287240) (lf 118760746287240)) (lf 13872496543863466164312) (lf 1736788)) (node (node (lf 1351717) (lf 882780298318872584) (lf 1351717) (lf 1351717)) (lf 66526426882133) (lf 3359035) (lf 7896107283534492270646)) (node (node (lf 12886352044) (lf 693631313126834188) (lf 12886352044) (lf 12886352044)) (lf 53332690034719) (lf 3449251) (lf 125357211287616))) (node (node (node (lf 9887652997286160605188) (lf 125359358771296) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1153027620231053472) (lf 972865486348402720) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16175177901) (lf 102266124582956)) (node (node (lf 33537051025421) (lf 137999044821018) (lf 33537051025421) (lf 33537051025421)) (lf 1974477) (lf 761917) (lf 1884262)) (node (node (lf 126456052375714) (lf 693629116385280008) (lf 126456052375714) (lf 126456052375714)) (lf 123709622509781) (lf 3375437) (lf 119858981978166)) (node (node (lf 12349489316) (lf 720658405899026452) (lf 12349489316) (lf 12349489316)) (lf 827491) (lf 102265050841116) (lf 9150566955237920948296))) (node (node (node (lf 3288473609) (lf 1130491476527284232) (lf 3288473609) (lf 3288473609)) (node (lf 125908377182403) (lf 792726999885283370) (lf 125908377182403) (lf 125908377182403)) (lf 974947) (lf 136351656640566)) (node (node (lf 4228112411) (lf 137999850258470) (lf 4228112411) (lf 4228112411)) (lf 14295916691) (lf 3187075) (lf 8412580083304722071596)) (node (node (lf 33538393350181) (lf 855758702970912776) (lf 33538393350181) (lf 33538393350181)) (lf 52232909840411) (lf 3318163) (lf 112162668904506)) (node (node (lf 9076626847213796245654) (lf 87965628104724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909316706469) (lf 7822194192156302082076) (lf 8855392030659290234956)))) (node (node (node (node (lf 1161964990027153412) (lf 9150548947436481200212) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4094009373) (lf 828750302432985110) (lf 4094009373) (lf 4094009373)) (lf 62129454243941) (lf 8412580074508629049372)) (node (node (lf 1543675913) (lf 137998105427980) (lf 1543675913) (lf 1543675913)) (node (lf 57729259987013) (lf 882809987951788094) (lf 57729259987013) (lf 57729259987013)) (lf 8121147479) (lf 131954818023496)) (node (node (lf 2885984291) (lf 16845226078) (lf 2885984291) (lf 2885984291)) (lf 52232641372183) (lf 3490077) (lf 119858310889516)) (node (node (lf 7449485359) (lf 101164465160204) (lf 7449485359) (lf 7449485359)) (lf 6241755165) (lf 3408241) (lf 7896161332227578953792))) (node (node (node (lf 13221798021) (lf 9150593984532266614870) (lf 13221798021) (lf 13221798021)) (node (lf 1441187619047702560) (lf 720660607472500762) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 925805) (lf 8412679153700431380508)) (node (node (lf 120409073885339) (lf 1130507970141470742) (lf 120409073885339) (lf 120409073885339)) (node (lf 12249124504285601153092) (lf 6980091974) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 141303956299993) (lf 1753174)) (node (node (lf 15369281699) (lf 74774172827656) (lf 15369281699) (lf 15369281699)) (lf 5973401673) (lf 3350935) (lf 7822338321638029361206)) (node (node (lf 1466419) (lf 7231844329804901122060) (lf 1466419) (lf 1466419)) (lf 1585320401457315872) (lf 3187075) (lf 8265060189303468556360))) (node (node (node (lf 112711552966797) (lf 8855473108646722584676) (lf 112711552966797) (lf 112711552966797)) (node (lf 14161584323) (lf 87968313049120) (lf 14161584323) (lf 14161584323)) (lf 1080994217999302828) (lf 116559775957036)) (node (node (lf 88521223397517) (lf 1130500274231050272) (lf 88521223397517) (lf 88521223397517)) (lf 15101173961) (lf 2056413) (lf 6863008545114027376684)) (node (node (lf 102815948431523) (lf 7969714090555602108424) (lf 102815948431523) (lf 102815948431523)) (lf 136903762043081) (lf 3375445) (lf 126456051843126)) (node (node (lf 1499191) (lf 882787994900283412) (lf 1499191) (lf 1499191)) (lf 15369789603) (lf 116558702215196) (lf 8855464086054305038408))) (node (node (node (lf 10403111059) (lf 1130500272620437512) (lf 10403111059) (lf 10403111059)) (node (lf 117111478853765) (lf 882798992432857130) (lf 117111478853765) (lf 117111478853765)) (lf 2056439) (lf 131953878499386)) (node (node (lf 6375858207) (lf 138000118399018) (lf 6375858207) (lf 6375858207)) (lf 14698569923) (lf 3482023) (lf 7822320301741961707564)) (node (node (lf 90673421238059478307651596) (lf 882780300735184904) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12765570287955624935450) (lf 3473761) (lf 8412679170193105797178)) (node (node (lf 16711622839) (lf 104465953177620) (lf 16711622839) (lf 16711622839)) (lf 125909249589412) (lf 94568469331996) (lf 117661435084876)))) (node (node (node (node (lf 1335443) (lf 119860995244116) (lf 1335443) (lf 1335443)) (node (lf 11732417495893935505438) (lf 792716004769005590) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 62129454243913) (lf 8265042150715703230492)) (node (node (lf 5972877321) (lf 138000118136852) (lf 5972877321) (lf 5972877321)) (node (lf 57729259986953) (lf 972881979022852158) (lf 57729259986953) (lf 57729259986953)) (lf 16712130791) (lf 125358016593996)) (node (node (lf 11476967587) (lf 5903588682303826657288) (lf 11476967587) (lf 11476967587)) (lf 135254427492562) (lf 3309863) (lf 8855473077860397006892)) (node (node (lf 7449468967) (lf 76970780164108) (lf 7449468967) (lf 7449468967)) (lf 15101305045) (lf 3539313) (lf 8265105220901695832128))) (node (node (node (lf 1122436) (lf 126458199326806) (lf 1122436) (lf 1122436)) (node (lf 106115691389089) (lf 765699904562872352) (lf 106115691389089) (lf 106115691389089)) (lf 7584194661) (lf 119857237147676)) (node (node (lf 119859250954395) (lf 1130491477735243802) (lf 119859250954395) (lf 119859250954395)) (node (lf 15906480325) (lf 118754638626904) (lf 15906480325) (lf 15906480325)) (lf 140754200477912) (lf 131956428636256)) (node (node (lf 15369281669) (lf 828744803935240200) (lf 15369281669) (lf 15369281669)) (lf 6510288981) (lf 3506497) (lf 8265096208204882935862)) (node (node (lf 1466531) (lf 738667311682322444) (lf 1466531) (lf 1466531)) (lf 15101304993) (lf 3416479) (lf 7896161336625625464904))) (node (node (node (lf 112161730035853) (lf 9150666050922397696102) (lf 112161730035853) (lf 112161730035853)) (node (lf 46734412161093) (lf 792723701350400036) (lf 46734412161093) (lf 46734412161093)) (lf 62129856946225) (lf 1409068)) (node (node (lf 120957017759898) (lf 137999447474208) (lf 120957017759898) (lf 120957017759898)) (lf 131956429390024) (lf 140754267504860) (lf 8486340038001930223660)) (node (node (lf 102266125508770) (lf 765686710423339016) (lf 102266125508770) (lf 102266125508770)) (lf 136904298930377) (lf 3539285) (lf 7896071256936496496698)) (node (node (lf 11437512784544503578646) (lf 855768595756695572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1876069) (lf 125354795368476) (lf 9150620998433449492552))) (node (node (node (lf 14161240211) (lf 137997836664840) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 7969849220534656024624) (lf 125907840311429) (lf 125907840311429)) (lf 2056419) (lf 119859653066816)) (node (node (lf 6509830173) (lf 138000521216048) (lf 6509830173) (lf 6509830173)) (lf 102762974726248130400632900) (lf 3293453) (lf 8043699245025388494892)) (node (node (lf 130303739125925) (lf 74773770616840) (lf 130303739125925) (lf 130303739125925)) (lf 1126020867820241050) (lf 3424613) (lf 125356808634426)) (node (node (lf 34638710399003) (lf 104460584468500) (lf 34638710399003) (lf 34638710399003)) (lf 61029942616135) (lf 8264961085922410414108) (lf 119860458373196)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (node (lf 105565935583414) (lf 7969876227838769135638) (lf 105565935583414) (lf 105565935583414)) (lf 66527500738633) (lf 8412634117704157593628)) (node (node (lf 5972959241) (lf 16844931092) (lf 5972959241) (lf 5972959241)) (node (lf 57730333745161) (lf 972885277557702724) (lf 57730333745161) (lf 57730333745161)) (lf 16577781943) (lf 125358553464916)) (node (node (lf 12013854883) (lf 747672307484491784) (lf 12013854883) (lf 12013854883)) (lf 135254427492502) (lf 3522861) (lf 7379562420672666271798)) (node (node (lf 11215908654132681342992) (lf 76973196083212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832803997) (lf 3252619) (lf 8265123235300205346880))) (node (node (node (lf 1638537) (lf 125358956118106) (lf 1638537) (lf 1638537)) (node (lf 141300197695665) (lf 855771896439357472) (lf 141300197695665) (lf 141300197695665)) (lf 7315693613) (lf 125354795368476)) (node (node (lf 18143888236565) (lf 138001058578458) (lf 18143888236565) (lf 18143888236565)) (lf 130305886822541) (lf 140754200232120) (lf 136354743648356)) (node (node (lf 1324114369164197927) (lf 7969669054559328321544) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 66526963769417) (lf 3227975) (lf 8412679167994082541622)) (node (node (lf 12282388627) (lf 792710507210866700) (lf 12282388627) (lf 12282388627)) (lf 17248821409) (lf 3539325) (lf 8265105225299742343240))) (node (node (node (lf 148437157003280) (lf 16845283422) (lf 148437157003280) (lf 148437157003280)) (node (lf 117111478853827) (lf 855775196047982630) (lf 117111478853827) (lf 117111478853827)) (lf 1657386792527921200) (lf 117659958689846)) (node (node (lf 2214846487) (lf 1130496976098770982) (lf 2214846487) (lf 2214846487)) (lf 6107619411) (lf 17248952545) (lf 7527136367765052981292)) (node (node (lf 33538393350187) (lf 7231979435594699227144) (lf 33538393350187) (lf 33538393350187)) (lf 1117015867454570696) (lf 3391835) (lf 105565599039546)) (node (node (lf 135802102669463) (lf 84669374873620) (lf 135802102669463) (lf 135802102669463)) (lf 107598678058756990325784612) (lf 1277980) (lf 136352864600136))) (node (node (node (lf 5838921751) (lf 137997836943368) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 972874283917967408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859763) (lf 1572928)) (node (node (lf 123708011454621) (lf 138001460576318) (lf 123708011454621) (lf 123708011454621)) (lf 121510599237829) (lf 3260687) (lf 112161729380396)) (node (node (lf 130303739076749) (lf 74774173515784) (lf 130303739076749) (lf 130303739076749)) (lf 6241869909) (lf 3457383) (lf 7896107289032050409536)) (node (node (lf 1126004372998078634) (lf 118753161953300) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 61029808136231) (lf 7896044218846057807900) (lf 8855464088253328293964))))) (node (node (node (node (node (lf 548869) (lf 8265105231896812109908) (lf 548869) (lf 548869)) (node (lf 4094124061) (lf 6980091924) (lf 4094124061) (lf 4094124061)) (lf 135255434215590) (lf 7822284264148849655836)) (node (node (lf 117659959222418) (lf 1130500272888872972) (lf 117659959222418) (lf 117659959222418)) (node (lf 1468229559387742274) (lf 882809985267433534) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 958549) (lf 123158724870216)) (node (node (lf 123158188531868) (lf 16845094986) (lf 123158188531868) (lf 123158188531868)) (lf 120960776315076) (lf 3522841) (lf 117659287601196)) (node (node (lf 3288719403) (lf 747674506507747340) (lf 3288719403) (lf 3288719403)) (lf 6510321693) (lf 3285391) (lf 8265060184905422045248))) (node (node (node (lf 13221568645) (lf 119861129461846) (lf 13221568645) (lf 13221568645)) (node (lf 35738356260913) (lf 972859989864153110) (lf 35738356260913) (lf 35738356260913)) (lf 1630363545496207402) (lf 8855392004271011168284)) (node (node (lf 10404224882845128286226) (lf 1130496975025029142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 50032947060803) (lf 107759522349124) (lf 50032947060803) (lf 50032947060803)) (lf 1693419988264583272) (lf 125358687682646)) (node (node (lf 1315075282931302404) (lf 74771488473096) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 5973401685) (lf 3391803) (lf 8265042165009354391606)) (node (node (lf 16107577516) (lf 7969687071156861091852) (lf 16107577516) (lf 16107577516)) (lf 1843297) (lf 3473785) (lf 126456722931776))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1153027619828400288) (lf 87967910117408) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15906676941) (lf 105564659515436)) (node (node (lf 18143888187405) (lf 137999044952090) (lf 18143888187405) (lf 18143888187405)) (lf 1843401) (lf 1711431637323710524) (lf 136355548954736)) (node (node (lf 1400875) (lf 828750301493461000) (lf 1400875) (lf 1400875)) (lf 119311441764553) (lf 3440973) (lf 8412724203990356328502)) (node (node (lf 1507506) (lf 792716001010696212) (lf 1507506) (lf 1507506)) (lf 843875) (lf 105563585773596) (lf 119860189937736))) (node (node (node (lf 3288604689) (lf 1130493675550572552) (lf 3288604689) (lf 3288604689)) (node (lf 117111747322053) (lf 972878685991010346) (lf 117111747322053) (lf 117111747322053)) (lf 974931) (lf 1490998)) (node (node (lf 6375596059) (lf 1130500274902138922) (lf 6375596059) (lf 6375596059)) (lf 14698602707) (lf 3195139) (lf 8486367059599694495788)) (node (node (lf 26941055082509) (lf 855758703373565960) (lf 26941055082509) (lf 26941055082509)) (lf 50033349713947) (lf 3375457) (lf 8265096210403906191418)) (node (node (lf 9076653869361651826838) (lf 972865486348091412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 130307497435301) (lf 7895981168451274506268) (lf 116561923440716)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (node (lf 1564735) (lf 7010483406417541988374) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 105563585773596)) (node (node (lf 5972877333) (lf 137998775795732) (lf 5972877333) (lf 5972877333)) (node (lf 40136939708425) (lf 972881979022819390) (lf 40136939708425) (lf 40136939708425)) (lf 8121147447) (lf 136352864600136)) (node (node (lf 2886000675) (lf 630578715964833800) (lf 2886000675) (lf 2886000675)) (lf 103367511432038939215151126) (lf 3195173) (lf 123156845821996)) (node (node (lf 3154468903) (lf 855760899175251980) (lf 3154468903) (lf 3154468903)) (lf 15101305051) (lf 3441009) (lf 8043735284817523802176))) (node (node (node (lf 882795696314450053) (lf 123159664394326) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11806208975238779502624) (lf 7969714100451206758426) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 893029) (lf 117658213859356)) (node (node (lf 120409073868947) (lf 137998776221718) (lf 120409073868947) (lf 120409073868947)) (node (lf 12249124504285601153036) (lf 7382827078) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 141303956299961) (lf 131956025983066)) (node (node (lf 11611185285) (lf 5903633718300100444168) (lf 11611185285) (lf 11611185285)) (lf 8120901719) (lf 3375425) (lf 7896125297933001785398)) (node (node (lf 3959873587) (lf 720652910891106316) (lf 3959873587) (lf 3959873587)) (lf 1585320401323098144) (lf 3219847) (lf 8412634141893413404744))) (node (node (node (lf 94568470126724) (lf 9150621013826612281444) (lf 94568470126724) (lf 94568470126724)) (node (lf 15235326147) (lf 7969759141945038684196) (lf 15235326147) (lf 15235326147)) (lf 7584211047) (lf 117659287601196)) (node (node (lf 121506840682651) (lf 855771897982861344) (lf 121506840682651) (lf 121506840682651)) (lf 16174915785) (lf 2105581) (lf 100067101294636)) (node (node (lf 102266125508770) (lf 720650714149552136) (lf 102266125508770) (lf 102266125508770)) (lf 123709622493385) (lf 3391829) (lf 131953610063926)) (node (node (lf 34638307680295) (lf 82468069883924) (lf 34638307680295) (lf 34638307680295)) (lf 15504007363) (lf 117658213859356) (lf 9150611991234194735176))) (node (node (node (lf 12013723795) (lf 138001058430984) (lf 12013723795) (lf 12013723795)) (node (lf 125907571875973) (lf 93465468256298) (lf 125907571875973) (lf 125907571875973)) (lf 2023651) (lf 1523770)) (node (node (lf 1318945) (lf 138000118562858) (lf 1318945) (lf 1318945)) (lf 14698569875) (lf 3178761) (lf 8265042159511796252716)) (node (node (lf 97318390292621) (lf 972852292208869384) (lf 97318390292621) (lf 97318390292621)) (lf 12765561280206010400794) (lf 3490145) (lf 117660227125306)) (node (node (lf 16711688377) (lf 118759604551700) (lf 16711688377) (lf 16711688377)) (lf 1062975421309026468) (lf 6863008536317934354460) (lf 8265123241897275113548)))) (node (node (node (node (lf 1597587) (lf 8486511196778003169364) (lf 1597587) (lf 1597587)) (node (lf 11732417495893667069982) (lf 855785094336987158) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 66527500755017) (lf 9150485866255372320796)) (node (node (lf 2214764553) (lf 138000520839188) (lf 2214764553) (lf 2214764553)) (node (lf 57730333745221) (lf 972881980096708670) (lf 57730333745221) (lf 57730333745221)) (lf 16712130775) (lf 131955086458956)) (node (node (lf 12013838499) (lf 675614712372822024) (lf 12013838499) (lf 12013838499)) (lf 118761685926038) (lf 3309867) (lf 126455380754476)) (node (node (lf 7449600047) (lf 972854491231715340) (lf 7449600047) (lf 7449600047)) (lf 15101305037) (lf 3359091) (lf 8412679173491640680512))) (node (node (node (lf 13422895236) (lf 131955757547606) (lf 13422895236) (lf 13422895236)) (node (lf 141300197744825) (lf 972878685319921696) (lf 141300197744825) (lf 141300197744825)) (lf 7584194637) (lf 8412724189696705167388)) (node (node (lf 981886983818403986) (lf 1130494776270176282) (lf 981886983818403986) (lf 981886983818403986)) (lf 13758931085) (lf 140754200477880) (lf 1835104)) (node (node (lf 1026915284114751620) (lf 7010438362724686807048) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526426865737) (lf 3522881) (lf 116560447045686)) (node (node (lf 1466515) (lf 7969759128750899150860) (lf 1466515) (lf 1466515)) (lf 17248821465) (lf 3441021) (lf 8265096218100487585864))) (node (node (node (lf 918828892453707908) (lf 131956831289446) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 55530505183301) (lf 7969849213937586257956) (lf 55530505183301) (lf 55530505183301)) (lf 1657386792662171752) (lf 109963377180726)) (node (node (lf 120956816408716) (lf 137999447605280) (lf 120956816408716) (lf 120956816408716)) (lf 1728595) (lf 17249018097) (lf 8855274919476792344620)) (node (node (lf 12483649698) (lf 792708308187611144) (lf 12483649698) (lf 12483649698)) (lf 1008925627905638600) (lf 3359063) (lf 8265006138411358617658)) (node (node (lf 105015777091751) (lf 882790193923571732) (lf 105015777091751) (lf 105015777091751)) (lf 57731139018789) (lf 126454307012636) (lf 126457259802696))) (node (node (node (lf 945853788618670227) (lf 137997836697608) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 125908377182341) (lf 855780693606121520) (lf 125908377182341) (lf 125908377182341)) (lf 2056403) (lf 123158187999296)) (node (node (lf 53328528777233) (lf 138000521347120) (lf 53328528777233) (lf 53328528777233)) (lf 102762974726248130400632852) (lf 3162383) (lf 8265060173910305767468)) (node (node (lf 97318390243469) (lf 972852293282758664) (lf 97318390243469) (lf 97318390243469)) (lf 137453652033690) (lf 3457381) (lf 126456320278586)) (node (node (lf 34638576115739) (lf 104460987121684) (lf 34638576115739) (lf 34638576115739)) (lf 57731273252903) (lf 100066027552796) (lf 8412724216084984234060)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (node (lf 12886466746) (lf 882787997316579350) (lf 12886466746) (lf 12886466746)) (lf 66528037642313) (lf 8855355975473992138780)) (node (node (lf 1261056276323024916) (lf 16845226004) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13490495625) (lf 107759119417412) (lf 13490495625) (lf 13490495625)) (lf 16577650871) (lf 126458065109076)) (node (node (lf 15235080355) (lf 792708304429285384) (lf 15235080355) (lf 15235080355)) (lf 135254360342678) (lf 3178801) (lf 7896071254737473241142)) (node (node (lf 11216124826914795126800) (lf 5903633720499123699724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832738461) (lf 3375481) (lf 119859653066816))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (node (lf 141300197695649) (lf 855771897110446112) (lf 141300197695649) (lf 141300197695649)) (lf 7315497005) (lf 126454307012636)) (node (node (lf 18143888236557) (lf 1130507970409906202) (lf 18143888236557) (lf 18143888236557)) (lf 1062970472097415308) (lf 2056411) (lf 1867876)) (node (node (lf 127005875298467) (lf 675614717875765256) (lf 127005875298467) (lf 127005875298467)) (lf 6510288969) (lf 3260743) (lf 8486466144289054965814)) (node (node (lf 12550824099) (lf 7969849200743446724620) (lf 12550824099) (lf 12550824099)) (lf 1153045214430691488) (lf 3383707) (lf 9150548940839411433544))) (node (node (node (lf 1140957193) (lf 1130480481410842632) (lf 1140957193) (lf 1140957193)) (node (lf 125907571876035) (lf 91266847653926) (lf 125907571876035) (lf 125907571876035)) (lf 16175177905) (lf 123157516910646)) (node (node (lf 4228128799) (lf 1130507971215212582) (lf 4228128799) (lf 4228128799)) (lf 14430150867) (lf 17248952513) (lf 7822284272944942678060)) (node (node (lf 26941055131661) (lf 855758700689211400) (lf 26941055131661) (lf 26941055131661)) (lf 1117015867454554312) (lf 3440987) (lf 7822320309438543102010)) (node (node (lf 105015642742935) (lf 101165807435796) (lf 105015642742935) (lf 105015642742935)) (lf 107598678076771388835266596) (lf 6715389547731715719196) (lf 8043735291414593568844))) (node (node (node (lf 10256777044239291965458) (lf 137997836992520) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8412670170696942895236) (lf 96764406071344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1728691) (lf 112163608428616)) (node (node (lf 12886220956) (lf 138001460740158) (lf 12886220956) (lf 12886220956)) (lf 990910679573217476) (lf 3293455) (lf 8043735273822407524396)) (node (node (lf 1062946280693907620) (lf 675616911396077580) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6241869901) (lf 3359083) (lf 8265042170506912530496)) (node (node (lf 1126004372998078618) (lf 6979895316) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 108203214782563847118798918) (lf 8264979100320919928860) (lf 125358016593996))))) (node (node (node (node (node (lf 286739) (lf 8412679184486756958292) (lf 286739) (lf 286739)) (node (lf 4362575917) (lf 5903651740395191353366) (lf 4362575917) (lf 4362575917)) (lf 16510673062) (lf 7896071240443822080028)) (node (node (lf 14362787991) (lf 137998105133068) (lf 14362787991) (lf 14362787991)) (node (lf 1646665) (lf 7969876249829001691198) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 125357748158536)) (node (node (lf 1335331) (lf 16845176906) (lf 1335331) (lf 1335331)) (lf 1761367) (lf 3277083) (lf 8265123224305089069100)) (node (node (lf 3288719399) (lf 765688905285664780) (lf 3288719399) (lf 3288719399)) (lf 6241820749) (lf 3309935) (lf 8412634137495366893632))) (node (node (node (lf 11074117765) (lf 8412724221582542372950) (lf 11074117765) (lf 11074117765)) (node (lf 35738356162593) (lf 7010483408616565243930) (lf 35738356162593) (lf 35738356162593)) (lf 1630362445313294378) (lf 116558702215196)) (node (node (lf 102814874558611) (lf 1130500273559961622) (lf 102814874558611) (lf 102814874558611)) (node (lf 6107537483) (lf 6979928134) (lf 6107537483) (lf 6107537483)) (lf 1693419988264583256) (lf 131955757547606)) (node (node (lf 11611185315) (lf 972852292208459784) (lf 11611185315) (lf 11611185315)) (lf 66526963769431) (lf 3244351) (lf 9150485880549023481910)) (node (node (lf 16107700401) (lf 6125039685380314759180) (lf 16107700401) (lf 16107700401)) (lf 1585320401457348696) (lf 3506553) (lf 131954281152576))) (node (node (node (lf 95118293049477) (lf 131956428636256) (lf 95118293049477) (lf 95118293049477)) (node (lf 4765294659) (lf 87967910150176) (lf 4765294659) (lf 4765294659)) (lf 15906676909) (lf 109962706092076)) (node (node (lf 33537319477261) (lf 1130496975696117792) (lf 33537319477261) (lf 33537319477261)) (lf 1974473) (lf 2105595) (lf 1966192)) (node (node (lf 3959791659) (lf 7231844327605877866504) (lf 3959791659) (lf 3959791659)) (lf 136903762043093) (lf 3457357) (lf 123157516910646)) (node (node (lf 1458340) (lf 101165136265236) (lf 1458340) (lf 1458340)) (lf 15504023779) (lf 109961632350236) (lf 123158724870216))) (node (node (node (lf 1204243) (lf 1130494775062216712) (lf 1204243) (lf 1204243)) (node (lf 125907840344261) (lf 101166479114282) (lf 125907840344261) (lf 125907840344261)) (lf 811091) (lf 105565599039546)) (node (node (lf 4228112407) (lf 1130507971483648042) (lf 4228112407) (lf 4228112407)) (lf 14430134467) (lf 3252619) (lf 8855301941074556616748)) (node (node (lf 59926672416805) (lf 882780298453483528) (lf 59926672416805) (lf 59926672416805)) (lf 12765570287955625001034) (lf 3408225) (lf 116560715481146)) (node (node (lf 9076653868811560468630) (lf 87967909806100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129757741859012) (lf 8264916049926136627228) (lf 8265105227498765598796)))) (node (node (node (node (lf 1335429) (lf 8265123246295321624660) (lf 1335429) (lf 1335429)) (node (lf 35738356244535) (lf 7969714098252183502870) (lf 35738356244535) (lf 35738356244535)) (lf 57731273498697) (lf 7822320292945868685340)) (node (node (lf 2214780937) (lf 137999446966292) (lf 2214780937) (lf 2214780937)) (node (lf 57730333745223) (lf 104460584534078) (lf 57730333745223) (lf 57730333745223)) (lf 7986798679) (lf 1638472)) (node (node (lf 6644097059) (lf 5534653800828964536328) (lf 6644097059) (lf 6644097059)) (lf 119311441748119) (lf 3162407) (lf 8855464070661142249516)) (node (node (lf 7449468971) (lf 882782497342128140) (lf 7449468971) (lf 7449468971)) (lf 14832853205) (lf 3457393) (lf 116561118134336))) (node (node (node (lf 1122313) (lf 8855464093750886432854) (lf 1122313) (lf 1122313)) (node (lf 1441187618913386528) (lf 7969876230037792391194) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 893005) (lf 8265123215508996046876)) (node (node (lf 102265051635858) (lf 137998776385558) (lf 102265051635858) (lf 102265051635858)) (node (lf 100344827939107644646129676) (lf 118754235842634) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 136905775325369) (lf 1785946)) (node (node (lf 15369347237) (lf 6124994647185017716744) (lf 15369347237) (lf 15369347237)) (lf 53332287332425) (lf 3408193) (lf 8265060179407863906358)) (node (node (lf 1499315) (lf 7969714092754625363980) (lf 1499315) (lf 1499315)) (lf 15101305049) (lf 3375485) (lf 9150503904843137646664))) (node (node (node (lf 112160656171140) (lf 9150666049822886068324) (lf 112160656171140) (lf 112160656171140)) (node (lf 124258908405955) (lf 765702103586127908) (lf 124258908405955) (lf 124258908405955)) (lf 1648379043718676526) (lf 131952938975276)) (node (node (lf 121506840682637) (lf 87968782565408) (lf 121506840682637) (lf 121506840682637)) (lf 16175079629) (lf 2105565) (lf 7084387488397454164012)) (node (node (lf 11544125602) (lf 7231871349203642138632) (lf 11544125602) (lf 11544125602)) (lf 136904298930389) (lf 3473749) (lf 7379562422871689527354)) (node (node (lf 34638307581975) (lf 972859988789870612) (lf 34638307581975) (lf 34638307581975)) (lf 15504007331) (lf 119857237147676) (lf 125357748158536))) (node (node (node (lf 14161207443) (lf 1130507969201946632) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 972870984980430890) (lf 125908377247941) (lf 125908377247941)) (lf 2023635) (lf 109964048269376)) (node (node (lf 53328528793629) (lf 138000118693930) (lf 53328528793629) (lf 53328528793629)) (lf 8043744303020015894674) (lf 3178765) (lf 109962706092076)) (node (node (lf 130304007577771) (lf 74773770584072) (lf 130304007577771) (lf 130304007577771)) (lf 137453719216338) (lf 3514795) (lf 119859250413626)) (node (node (lf 136352328261814) (lf 972881979022753812) (lf 136352328261814) (lf 136352328261814)) (lf 129757741613220) (lf 7527091322972686172188) (lf 8412697194487219961932)))) (node (node (node (node (lf 1597603) (lf 8855446078252865290324) (lf 1597603) (lf 1597603)) (node (lf 11732412989545260630046) (lf 972878684648833046) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 66528037642341) (lf 8043699236229295472668)) (node (node (lf 5972959253) (lf 16845832212) (lf 5972959253) (lf 5972959253)) (node (lf 48933166948361) (lf 972881980499361854) (lf 48933166948361) (lf 48933166948361)) (lf 16712130743) (lf 1671244)) (node (node (lf 15235063971) (lf 693629111150739464) (lf 15235063971) (lf 15235063971)) (lf 1108004270019068054) (lf 3440941) (lf 131952938975276)) (node (node (lf 1450033) (lf 76972122341388) (lf 1450033) (lf 1450033)) (lf 15101304989) (lf 3391859) (lf 8855401031261475225664))) (node (node (node (lf 13422895236) (lf 136353804124246) (lf 13422895236) (lf 13422895236)) (node (lf 106115691323553) (lf 101165808025632) (lf 106115691323553) (lf 106115691323553)) (lf 7584194605) (lf 9150593952646429409308)) (node (node (lf 119859250946194) (lf 1130496975293464602) (lf 119859250946194) (lf 119859250946194)) (lf 14832738445) (lf 1153058410315055288) (lf 126459138850916)) (node (node (lf 1324087980348203042) (lf 7231799291609604079624) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5973385289) (lf 3547567) (lf 8043744286519220420662)) (node (node (lf 12550856883) (lf 765688909446594572) (lf 12550856883) (lf 12550856883)) (lf 15101272225) (lf 3473789) (lf 9150539933640156676168))) (node (node (node (lf 253969) (lf 136354877866086) (lf 253969) (lf 253969)) (node (lf 55531042054213) (lf 855774096536354852) (lf 55531042054213) (lf 55531042054213)) (lf 13577312605488510992432) (lf 112162400469046)) (node (node (lf 120957017759884) (lf 137999715909668) (lf 120957017759884) (lf 120957017759884)) (lf 5839167571) (lf 17249018081) (lf 102266124582956)) (node (node (lf 1417261) (lf 855785093397463048) (lf 1417261) (lf 1417261)) (lf 1117015867454570708) (lf 3424599) (lf 8486367067296275890234)) (node (node (lf 105015777091735) (lf 84667093172244) (lf 105015777091735) (lf 105015777091735)) (lf 107598678076773038304280644) (lf 131951865233436) (lf 9150666034429723279432))) (node (node (node (lf 5704491029) (lf 1130522262853320712) (lf 5704491029) (lf 5704491029)) (node (lf 8412670172896167502018) (lf 972874282441457712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056371) (lf 131954281152576)) (node (node (lf 53330676293661) (lf 138003206307928) (lf 53330676293661) (lf 53330676293661)) (lf 102762974726248130400518164) (lf 3211535) (lf 8412634126500250615852)) (node (node (lf 130304007577765) (lf 972852293685411848) (lf 130304007577765) (lf 130304007577765)) (lf 1810525) (lf 3506533) (lf 136351925076026)) (node (node (lf 34638576050203) (lf 972885277557686292) (lf 34638576050203) (lf 34638576050203)) (lf 61029808365607) (lf 7084387479601361141788) (lf 8855446073854818779212)))) (node (node (node (node (lf 4630585349) (lf 131955623329876) (lf 4630585349) (lf 4630585349)) (node (lf 12886466742) (lf 972859988790263830) (lf 12886466742) (lf 12886466742)) (lf 7449894987) (lf 112160655638556)) (node (node (lf 1269787) (lf 1130491477466808342) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 107759119450180) (lf 119310502109321) (lf 119310502109321)) (lf 1117028512710705334) (lf 131955623329876)) (node (node (lf 12013887651) (lf 101164196724744) (lf 12013887651) (lf 12013887651)) (lf 1777753) (lf 3211569) (lf 8265006136212335362102)) (node (node (lf 11216124835161333678096) (lf 7010456379322219577356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 8265136760400524181660) (lf 3408249) (lf 8412724209487914467392))) (node (node (node (lf 42333143965709) (lf 131956025983066) (lf 42333143965709) (lf 42333143965709)) (node (lf 141300197630113) (lf 882793492593016864) (lf 141300197630113) (lf 141300197630113)) (lf 16175177957) (lf 136349911810076)) (node (node (lf 33537319477275) (lf 137999044624410) (lf 33537319477275) (lf 33537319477275)) (lf 1679561) (lf 2056379) (lf 131956831289446)) (node (node (lf 12215181474) (lf 675614718278418440) (lf 12215181474) (lf 12215181474)) (lf 8120967257) (lf 3293511) (lf 8855401025763917086774)) (node (node (lf 12550824083) (lf 7969876222341210996748) (lf 12550824083) (lf 12550824083)) (lf 1859683) (lf 94568469331996) (lf 117661166649416))) (node (node (node (lf 3288473613) (lf 137997836255240) (lf 3288473613) (lf 3288473613)) (node (lf 117111747289283) (lf 972868785957175334) (lf 117111747289283) (lf 117111747289283)) (lf 17248952497) (lf 126456051843126)) (node (node (lf 6375612447) (lf 137999849963558) (lf 6375612447) (lf 6375612447)) (lf 14698586323) (lf 17248821441) (lf 7896071249239915102252)) (node (node (lf 33538124898341) (lf 7969849198544423469064) (lf 33538124898341) (lf 33538124898341)) (lf 1794139) (lf 3490139) (lf 8265042167208377647162)) (node (node (lf 7010591510958326464662) (lf 855771894291628052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 107598678076773038304034852) (lf 6862963500321660567580) (lf 8265096220299510841420))) (node (node (node (lf 118209782145171) (lf 137998104690700) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172896167501956) (lf 104465953243198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1126035161941164210) (lf 116561655005256)) (node (node (lf 15033704604) (lf 138001460871230) (lf 15033704604) (lf 15033704604)) (lf 120960776315090) (lf 3326223) (lf 116559775957036)) (node (node (lf 1062946280693907596) (lf 693631310173995020) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6241869853) (lf 3391851) (lf 109964048269376)) (node (node (lf 1126002723126591642) (lf 7382548500) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16510673122) (lf 8412553052910864777244) (lf 126457528238156))))))
set_option maxRecDepth 524288 in
private def p19247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13e42cd851109ea16ac28e885b097e067c567822502ae054c0838113163604dc46b83f907ee07340b38594801713dc2d684e509ea16ac277810d097e05b40a881551112055c083801b0c7a010c15280a10015234603288fe8c7b006c0224227889a18f2087c05b09fa158c2c384f90b36144458d813b089e043c0e884530b2904361b1890916da23ac0c780e5021a016c030806311a223c411b88fb03ee240425f88f9120e0fcc3ba410d86c624245b688eb031e12fc27c859b0a22089c47d82210396043446c88de844f13f42b1858709f6161429489011212063c072846b08ea07dc10b821316d6072c1118b7511e2089c468808702060edc1894b75920224240d38451089e0fcc4834b11921211cc23584bf16212db61b18b6d00c60174478816d110d2c462048b110ee92db61b1890901ca12fc445815511be004c083819300b613e42cd8511026e072c040822116da073c47d4b6780c62d9a442c06300ba22125b9c06307ea2d9a5b8c1590ca52dae5b5890496df1084485476f897a12fc0fb876e89ff13fc02d4b6d915e0d8c4564b6b88ea11ac18e84bd097e1dbc3b68363061622b25b4c8c1118923d621088f496cf0a4c27348938116224a5b2c26107d92d8e0cc867a91c7089c30648dd91c6064c0ca88dc91c7238c0c888fe96c303cc3194b5f897a23ac1b1883c96bb108447d4b1b963604e2452c4211149165e2d9859708d12d6625e84bf16b2083c3b74b5b897a1e721f8c3f102812d6625e87428a83161429445158ac61452295c52b0a8105b625f816d02a1138e271805a96af097456c48978116225a44fc1f702910da61bc82db07420da2447c155030114962d98524911b12f425f80b30996035c01e8b19111e223404a889e89e714542b184f296ab05d459a4b53846e22e25a8c5a10a612d3e09181c6969b07a40e24b4b894a2d26262859f0b6616c22adc5b30ab52d1e07c83ac8b43168c2d04b4589fa016a455c8bd163222aa5a1c237166122a645488bb963222ea2a6c5b30a992d062068acc911f023c045888f019621fa460c8b70842230259fc02300650a7614e8860967b234406d88ac918f231c06c80db116e2c644524021804200da59dc3fb0d852cae25f815102aa055c0838b2a96732294449808b10d1140602d850100f92cde1db8102965b12fc23b846b165a078c1104b1191be0fec4804acf962206722cac469098a2b3c2ca4b35804e013229dc1cb027513a607d824489c713d42d584ee800b143c28984e309d213b429f800489cf016c27a84f909c6139c276853b000b00140184b338a26158c29f4b2784920c2c1424b2580260552465c0cb11952c5e23b81c48a0314042cd84f891b323640888ae7828223e6239846b07fd001600282828a0f161428348d988ee23540ea81c291ab12fc110488b897e2352032c4c9097e222c5938065164a05f446ac11902a9019659388d911c604244458157097e019402b8059162e235411b88f5044208740c6c1cb04462b9a032cb2711b2238c0848b33111612fc03288f502da23bc0c688f90442072c58d813691f32ccc03288f5046e23540308b1f10f9019659388d911c6042444581571656019446a8b2d11f12cae0c384bf00b62c4c27c822309ce086c28881cb026d2c9e5938b3510fa227447c808b03ae22c2065c0cb165d2c9e59588d5097e2c9c10d4b2b965621f459acb33004e00ca573c19b15ce04da599c88b16622c9625f8b2504392cc626484bf02fe060c08981548a7316ac29c4237897e08dc10e488b911623e2597c4bf097a02ca596c4bf04660872595c0951139222e44581e9165312fc10e488b8ca62c8c47784bf043608cc11888d511ea05640ae88d91116009c44e8033012a21f2593c23311f12c9611888f8964712fc0a84b2189d2144a58fc021006515fe2d9857e963b075c0404b1b8a26016c27484fc963312fc25e8b14853f0a7c01c4b17897e12f406c80db118a2c54458410d821a04da58ac06b016d2c4e0cd8b1180b614742d584f4961f044409f4b0d822205022c7c45709d713ac2c74035804a00d2585c4bf15f712f405b411d84ca0e6417e411b8236047423f452395f6148a584c1af03892c1e24b81eb096d2c1626a84b296070b741a382fe96030b7457fc39b05fd14b629685218b7a1482253c481094d2bf603d81d28a97152c2acc5bd0ab12bee2de859c8aab16f42aa4af980262bde00a83d0861b1244194807b06192bd61a784d709652bce25183a70b42168c2b44af187ce134417e4aef801a005413c4aed83fe2bae089814e95d3135c25d4ae78a1e16ac28e41ff897e07fa281c53d0b0a140a572c1b103852b8e26285730b4616d208ac115022e11fa18bc46d08f20c5a570c4d909752b7e22484d286370c6c237831490f30eec1d984d2853b21d41b18878806b0a7401a4add85ce0ba423e8ad903852b6e26282290b6216cc2974ad9826604ac00c4ad7891a0cfc2534ad588ea2b4e1ce84d295a313142ac8acf8b7a16ba566c481094a0f642b8c59f0a3316cc2b8416982d2131428c85910b6d2b2e2248ac9872a134a563c37d054e0db2562c47d03892b0e240848b065a129a560c07301612afe23c846f07fd2af6240848d094d2aee17082e300312ae60cc845a83f306b4107820103f12ade1bc83a105b60d9a55ac199086e05a2251c4810945) (ReplayFast.packedGroup 6 0xbf22c0c50d0b0109fe26a84d284ef09dc008827e91230dcc275845a911b12cc23683e8911711ec1f6488989f20fda443c4d709a5221623684b291070de41d44881871e0b7c17f44678a9a14641eb846705e521f616f830290f704bc0e348778362071a43ac49d063921ce134887185ba0c02437c269060921b61b984ef084d21ae23c83e907ce00ac125827890d30b7417f486784de0fb2432c4db09a5218e26f80fb0481218610681fc89eb13d41fb485f8ace0e9a42ec0ab0549216e1348af08edf0f2c00c463d89ba134a2dec26f060516ee1e583c9003116e619880d701da0eb22dbc2df053916561bd85948b6b2d4411545b39692128a2d8c1b103f516be1a88b048b5b16842c045ab86d215742d1c5a1094d166e1e184268b33137c269459585b20db2281c029009d0736124829300630a0c0e6803080fb0c2c593850300f9164e1cb80d68b230b9414e458785ca0e3414e4585826a06cc0e24583815e02cc039829c85430a8401d43d187a211fa2bec39b09a515ee43c81048af3093413c45758476134a2b9c1af0385117e22f845d09a515be22084d28adb0e64269456388822b4a2afc34505ba04722abc24d04f915461cc82fe8a93070423f454782f6134a29cc01704f514de08a81348a5314a404045358a160fe2294c06d0389149e15a80508a3b0fe4285822a849b0934125847e83cb009c0bd82bb00a1077e0ef847103c9146e59982828a27061c5b94069832201a21edc48307b50f7624183dc85ef121417b42f5890a0bd2252c481094912a624084a885e712141794511840e2ad21efc48307bd0f5e24183d687b3120c1ec450f8b46155a286c5a30ae50ec62d983b08a1714dc29a45058a6e146a280c5370a0913f62b7856c89f715bc2af44f98ade154227bc56f0a9113d62b7850a89df16442c144ed8b2215ea272c5910a8d138e2c88574898b16f42be44698b7a15e2229c5630b0d107e2d6850c87f316ec26243f78b7213121d8c5b109890dd62d784c486e716dc26243718b6a13121b7c59908d10d961cd8b0283fb12fc0fe4361897a0dc2152c4bd06e50a7625e836e83f712fc0fd4217897a0dd2005c00b10f9085600588768427002c43941f5801621c20f9c00b10d507460058868833f002c432419d8016218a0c6c00b10bd05b6005885c82cf002c4304107801621ea065c4df159101961a584950965016e1d883b909a5015e288859b0a4d00be58b801b097e08c410e401b803612f425f80b7002600bc25f8154805f006c25e84bf016e00340174037801621b2017c033001621d401788688037006c4458b6900ae006c005803710dd015e02b8477167e071a02cc1d90101015e00d888b00b100de239846b07fe015c0a04023804600da02cc00b053a1dbc434401b897e006c0aa805708d611cc204800b097a219c43e8873053a043202bc00f00650116271804480372da400d805711f607dc588405796de0d8c3b7842111a100be210887c803722dc239846b11d20744476840916bd002e00d816d097a12fc00580b7002605540058b1900b6006c03283f900ae032c5988653005e10840ae888680af059c46384211679002e02d816700ae016400d800b097e22d445c8215164605540ab821d0442041c0c64167842e059a0b6c4bf0442075444b801b097e08840ea800b1151059e00d847708d6059c0b68b1906ca2ca446a823103c505b603180610036002c5a988b282cf059c58c801b165a22320b3c05b001622e445a801b1656085202dc01b001611dc23584bf043a088411888bb03c5006e005801b1156022c44c401b8036222c10a8b190426006c44582151632222c0f9401b8016059c0b6841f1632084c46e801b02da107c58c847708d6079c1528b2306ca2c640fa83f7033e016c27c859b0a2213d42d5851d09de055c0ce8b13089a2d6458d813b054e000c08481cf008a22840b88880854b0d84152441f801622fa0b6c21702d907ce20f8893084207ca20fc8a511610fe647888f511c905b61fc84bd097e05b21fcc46b08e6102400588c5167622d21fbc8a7011622521b2c06100c6232c442419f9146022c448402f963200ba00dc01b11a22d7400d819e86c32c64210802e854b2c640fa4225889a1b1a00dc01b042f222c10a84bd097e02dc0098ae6842b002c5b4401b801612f425f801b120622fc05b801302aa23a421089008037002c0b388dd097a12fc00d816d963202dc00981550429006e00584bf118a22d4460816d02aa220c083805d0035085601781f50842084e456808b113507d645881f381162272017c02f1671074647783fb11b5073629c84ec833f002c25e84bf117a239c59280b682cf039c07588af1632230a0a8c5930a6e14d4117413796b22d6a005c00b021f12f4357410d87f620f2034c0e300d10286111821480d301a40e7850080370fec58d400b821a242c482800b00c60174479888902da006a005c10d1216241400588fd003612fc4458b2311c20554110821d02ae064c08381cb044604dc289850f0ac616ac27e851d00b6066c06c88f3046e234a005c10d1216002c445801a80170434485800b00371084476400b821a238448580e3032a016c27d85850a520d841b2885b001623cc00d84530142085c10981d1039a089420f85948143114c071819503ea07cc08783f907ee165200dc19500b6)) (q (ReplayFast.packedGroup 6 0x1fca203c4410732101a5dfc7f906fa20e25dbc41b06762edc1ec4bbd836e26a25ddc25106052ee612888be976f15c42514bb5891a2c920c0c43f120d052e0a58180976712243ff4b41885a2d023fac7f507060e1430d46038c061e141c586088c070e0c1c286028feb1fd41c5863497632ec43fc838b0c712ec61c183850c3d2ebe1c782df00560c0a430c09f10c12eb6409837d0fc922fe21688bf12a12eae21d83b092e315dc4a848f384ae25c42bbc8f30aed2ea625f8ad2974f0dec1c387f2974b00ac13e4ba385b213da5d0c25908cd2e7e10383f697230dec1c383810fd92d0621886e28b3705142cd4a2d972215da444c3c109122d023b7c3ef07d209cc3b7455381f222ba280c47b15d913de2428888813b01ec2a9850101390abe12c842f090a0fdc1b88a2d09ee1434157816114312e662168b98973b143450c4b9b836e08640fe4b99886210bc37b404f804e013a5cbc0f70a392e56217842d0fe92e4e217842d0c352e4627c82f6971f12641ff4b8d8f3a2adc3cc4b8b878610b45c4cae307b12e1e20a86b6970b2aec17f4b8381e6182a5c0c39904e20c0a0c4c48b0311217e2ad885e96f310cc5bc459b885a166a2dcc39d0b4e13f42dc490189f215da090c12102260fa22d6c4890b5a24025bfc47908da0c4a5bec267120d2dee12883e696f3105c5bbc3b116eb167c2544b738afe162c22a4b7189260ffa5b7c2e908fd152e16c85950a960bca43ac2e900fe21d25b6c4670b3d01160ca804487570eac2b2c5590ac92076226881c96d70a041fe49ff850227fa098c27302620fb25b4c0f7115d16062c083d896bf167c2514b5d883225c2064c0f7019128b621683c310d9062619388e68003062400049d3881a274a03ec0e900f928662168a2c8a3f147c50c4971885a25c23e8c40d0fa123ae1c988ea86c30e441b0451589ba14521eec42d07b92406215890085cb0e441724b5b80d6020256bc48115ad0d86055836083c306dc0f04b59868a0bf2088c111028516b62d684a6800b06c40fe4003800600123a8c75104020814302462d8c5a08143b64a2d84b20f724d2c42b085e10b43fd48d7934a235c5164b5387260bfa3e6c4190f99213620c8413083a21325a8c44d0fa92d2624d83c707fd2d1634684110d111f4e34387cd883a1aea33ec25904ae19f23e5c40b0832105c3e947c98f9a1f2c3e44b3d822604d259dc3cf00312ce60ff8220966704640a74b2d80d62c72595c0fd0206068c0d38b29872e136c4d64b2788720f5a4e9c4890782274c2524b2588722b3208dc3fb02352c661ce80d6962f06bc0e34b1387320c0a588c37b05b20bca457c8af07592bf6118821e934b031405d89a4876b111456943af876a0ebc2694af18332081c1174ae787ce2b6e23c830295ab0d741ad839905ba0c0a0c3c18700be13fa567cad5073a0c0a554c5a509512a6e0a381f89457122c253428f851e0a544b34a1994322a6c14d8a9c94330a5c14c8aa88a3f0a3414982911541107e20f851e93bb25bc144896a935b110c26949a396e207424a0c3c3085a0f6248bc3c707d1101e26e89ae8807101c236840292270e644344911922228ac06089ac9223031405d89a2913f28640478a3e8b7b0b741cc85bc91170e6c18140318062246448680bd122d00c6018891301822502018c0c501762442001c009000600c2296c43f07cd14560d082448a13111c269450785ae0bca278c959012224ca14fc089126508ae115808f012a271a115c9dd0116282a0fbc2b109a504e6223812f1116070a002c00502710526296822a8237064c09c40a5804a0a7a021cabb0601001e08d813e800307dc0ae8043014a0004003814880871424283851509e2227c0018042829306140a44ab58b6a12a24efc08303cd274e2cf851907ad26be25f84d293530b744cfc49d08fd242e21c890a92ef0b8413d497184ae25461e183d69217095420d83d6921313440694907878e0f9a482c2ab09ee15da481c1b5038d240622683c5084523fe12e826d003123f6014805491f7136425a48df871201dc46f48f987d211ec0e148f5915e0ea21b7c36f11e713e417948f1887e134a477c2a7156d23b627e83ac91d70d3417e48e981e60cfc1d648bb89320c62229c3931175113e22784531689239e2d1837091cb11f40e348e187860f62248c49115f9237e16b832505e9163e2c7837291bb138c1eb445986e613ac22c48db88f6071a46cc8db11b2277c06089a891b7236c513488991120bca2d9c4810b65236e4e980c5133d236605d80bd1319235e06089ae91a704640a048d185320f5434348cb8052014234dc69b0d22095433f411f823e048423f48c7956e0c9c1d088c58ab6159c1d448c3876e0d523e8c41b082e1f423e5c411082a10343e548c1882e0f7c45fc57109492176103822a85cb0b9442e48bd872e22ee1a1886887bb0f0c1ee48b98056155a45bc481157a081c5a448b5840e066456d48b3932a024c4be48b189ae12541a484b289e725dc4a8842112e105260ae804309e60522457c4fd07ed01c603880b6915b00ac00c48ab879a126c23f428387e60a0a0bcc17900a122a610c81b703f5229e1ce804b01ad1d462fc82090ea122961c984d291470e4c2cc48a187260bf244ec2e50549226e1328304913311ac269489785fa225623c83e6823b0b7c08e489385be) (q (ReplayFast.packedGroup 6 0x1f0407c81990f8a10640a8483587620dd42978559106a2b8e07c822e906b20fc1b4883495a31e743cc837915a20da256ec4c3040e1e743cc832917d129de15c84d29427110413f4909873a2f52212c3c3084923d6571895091370e440558bd488b702ac0d88bf482a3054422d485f80f6284a407c25717451f061ce835111351eee15382aa8f672e741b8459b840e23d22a5c2a704b22c442a5854f013e13bc2cd81fe8f370e6c18281c700561c56126827a8de712fc5e081ff0026005c177811e8b5b09644b845ab867a0ca43d9458d866e0c943dd451788622e7a024c049015606c42ca4459872202ac11a8233121226ba1d3c48507022dda0dec48b0b5504861738ad880931ad40248121059a04840248517037a12845f584e10d5e1a8c5e7844516fa099c1d383310d861044244844d0b46163422a43a78362303c5f8845907da1574576812b013e2f741b48835066b0b9c1274121809204843578beb0fba06f435183a70de61a5c19882a70b5a2f343cd83310362303c25f86ab0d860cd424c8ad708fe101433282e717ae2b72379c1b1100211642ae880f013e165657681c688b3168456b8b4d0e990e9e1988bcb036212041d3869706620a9c5e6879b066216b4250848108b22f0c3828b8f0e2911660d88c0f097e1e943cc849908fe10141738add17ae07ba1d3cbcb10021c5c3d3820706ea2e8c2ac82510f82203a0dec1bd0d5d0d9e0cc820708b106f635a81bd0d9108a61bc885f06cd06f65ef8049037a099c60041bd86f201245f58bd1074e1ea438c8821040e12141ba83f90ab2142c2ca809f000a06f4106822910b10e9e5f586a30092048434b804903521b1c5e883a707420a9c19986f28f3706c46078bf08de7194c33d86ab03320d2c53b43a7890a0de41d387890df6081c199879a874f0b641bc82a706ce156c2b38333074d04860d88c0f17e210fc0de852d07d2029c5ab40498d5e012409043358362303c5f88379097e169c27e83a70742071c355812b09322f74139c2e708fd048609082730d922fac37987f90f8e20641538253066a2c442a584f9013e169c5cd8b7b957a1d1a379cbd117d61f74347869717f61a8a139c04917d61bcc40c86f30dea0484424870d0f42081c13947c1813e2fe2379cbeb0fba048437986f110421bfc3dc878f09022dea379c48517d61f743e086f30f3a1f143858b7b840e154a3e0cbeb024206c46078bef0f8210fc04f87dd17a230241978c150f121bec1038bf116f62e8a3e0cbcb090a06c45f7809f0fba302c420879d0f8a1c2c3e0883e98172f2c2428c09182a1e2440188010df61f0620e87c09813121460c8c170f612f7e0d8889183da07122c7c1990b1d1f0610388908e0f07ac584427995ca07ac5fa412184f201260248c0104c2111409081b103fe029c56c876e84f31c1c3fc8beb0e0e1f9438387f318121c1c5f587dd0f620cbc242827917a21bec3c487eb040e0e843cdc0f911e91c1e6048beb055206c45f7809f17be206415486f517d61f7460687c10e0e1e6c1298337040e302a606c7c704a60cdc6094bdf85522fac13c81b117de027c3ee8c0d17be306c3dc42798362303c5f58bef014e2fc4608827898370cf45f4880c97bf10bc6048beb05521f740d88bef013e303460a84851832305a13cc27917bd30663bf82070ddd30461738c10982f0dd42ac880e982b094c1978c13854e152a606cbeb102630343e24c11897e12545f8847e981f04cc0e34c0d85521bcc5f58c090fba094c1978c0b0f3a081c3854c0b836212fc27b82d505ae071c0998bf108fe12544124c0997d613640f684bb896a12ec24a8354980f2fdc01480d4980b0b6c1d0830c9807094c27b4bef97de2f04576800f002e09e41f54c01809211145f883e697ff07540fd4bf5843e07f23fbc19908ad162613683ea88d311a42c44501870e1fda0dfc3c7171d06f621f8bf50a0206f40df88fe97fb0f1c1f54b91887e245a3eecb910fb92fee16c82a7065e094c17982ab09ca153a117c199045d1bc621784310de12fe65f78aed17820fb400784d117ef014406a45958b2a0a9c401480f85b22b1a3efc00f002e09e23eec7df07060de43ee47df8fbe0df44074bf597de2bb41f4427397221f1c41c8273066a2e8a379c42f08621bca37ac42f08621bd2139c7f904a61f1a024c39d088a012413982bc97e7206419d87b884230cfc40c405780ae08425f8c3cb07922f725f7c47b07962f025ebc1d517ad22460cc88908a970dec2a5412182422f725ebcb3317ae07ea5f6c48d09121d2a0efc2190106077a5f5cbe304ea098c0d881c702562f725f4c3690742217a5f3c48111cd0dae1bc83a70aca0daa5f2c2e315b12f8e1cd830308fa0b841718ad9038d2f865e080d5001e01425efcad907d52f765eb801917b7029c5e04bd9865a0d043dd4bd7837a06fc00c4bd58206034a114c19904512f4e1ba8559158d2f4621784310df52f3e218842b0e2d2f361d0885f156d2f2e217843108561be22a9c33d0aa5277e26684b28a030f9c28083ee8a6311145be4517888a2ea20b5c497036e05160fd81fd1666029c4ef403d8a2e14c4114822f041a03b40fd80d7028a00f40b5422d841a03b411640c9870a03225e4c43b13a52ef625f8bbc978f126c1e7847e978b2ccc0fd4bc3840e154a5e0c14f03fd2efe5df83790706) (ReplayFast.packedGroup 6 0xe5c01e84d30896086459b815e86bf06c42ae42d9869e07ba10cc2b30609077e26f80fb072e057e13c80d6807b06c4024815f043200f435186af0a96137c2cd8696807b08640af8049072e12fc26f84d3007a112c35181df00920d7c3a1837b05b21d34216868305961ca21afc2a9085a123426183a6843308640afc1b106be1a8c02484db0b3619ec1b08563085a081c0af845b06f62e8c12b82d10f61116e10387f302bf10b41c3815e875314642c0435f8ac200f41b0835f07522e9c22d858b0b2a152c40045958fe21c24103815e8b17162c2b1c70b0a961bea22dc79d0a961e221d4c35f175a0ea21afc6a306be0dec357435f8cf6116c024835f107d116e024858b0e160b64341845a8387048c0e144c3882e1c421d4c6ff0f1e207c103848316f10d860558594807b06c401e4279872e29da116c44d16d500f601e822d075209e4172836084f300f41d48820845b00f41d4822d00920e5c25f84df09a603ec13c422d8092130c11643dd87ba2c42116c82105ca210416c822c8987136c2cd43a99162012213cc2b9163100f601e82790752130c1b0c3611081130e024803d072e02ac5f043a9807a09e441043618a96200a13cc27900920e5c25f8887089603ec26b81ed08be091213cc27901561abc351854b0d2d09e65768278807b00f41d487b306c2012421688371042210442c82d706f61a0c16587da86cf012426d8366838707bc0e143a9809212fc41b882105ae08b426d856286cf0e5c4d7422d8e321ea4103842d090601241cb885903320d84420837b0a2e0ec427d852f045a027c1b3403d912200f20adc1ed048100f60ad803d06f61a8a01ec049072e12fc0ad84c3142615840248397097e0d84509870b10261e7441f819905961f145ae850d007905ae24983a882b72f7c25f8049072e284c2b0816b02b61a8c1afc2cb0f4e1c5c3ec8207101d056e35182d900921a0c1af849302b6116e16586ee82b7056c16587d486bf1a8c1af80490de6027c16582d90d061bbc16c86830596116a341c257083225c222dc2d909061dfc28b84fb06cf0db45a783668753135c1a984b282d72f7c25f8049072e284c2b0845b02d608341b0879d0e160ea441f445b897e01241cb8a1308b61a0c249870b107a056c41f468380920e5c25f8a130ac2116c37e879d0d060b5c41246838e16081c27b82570092135c25983530d051bf60248397097e284c24187dd02d608341b088110dfa22d43c647dd88b6204a116c1fd045a034a0adc40b089a056a25cc32d104d012602484b8831312040c4404983620122282c37d17a50f3624c847f079a2cea22ccbc70031109612f83028093012435a43d985ba21a41818345045f00ac13d81e1802e04d20a8c42507b101261178049038e2bb404f80ab03c2054435781bd02460e6c25f842d0d560b7443483450606094401589d3026a005c08a827b090e12643d988c110a905460e281c715da027c0f08505037a0e6c0a88049097e07bc35582dd08b106f619381bc8a0b071c57680ab0d5d138e1a2886888b30c0c24e82cd805614da117c42d0d4608bc0f082cd0662138c19884170d5e152c1d3c6970f661b1a166c459045f078444d86a3045e1414198842d074e105c20d815f0d2e1b1c166868e8a0b19ec103865283bf06c428281de88b306c410cc0ab000a2bb422c8ae483c3054436441df915208640f48b3303c212740ef47b389ba166a2c5c2070876120c1d8858b082e2ae2271c87708af048c3e0442589c62aa21bac1230a21057e5a787b282b710ec241815b07620dd45c5858b098a115c0ac842482b7056c2c585190afe23840af84248f831f0425447b389061eca3e0c57111c11c46251859f0a322d3c470459b88822ea22aec1ef038914d6103853510b914460f78ae487bb24041ee41e1836e2f140f0415182a21ad2282c01317b50ea624188b4855f07ac0e2422f87020de44094229873a284a0a8cbdf00921af4114804902a22e64117855d07521a5c1b281b10a0a0d941bc8483040e1b1c1fc85530f720a9c157449789aa125c0f584b486530de419488c5156d0ea6241851106f203e435583a106520ea42b3855b11dd14461bc87eb0df60e842884581969e28622aec89b0d5d144607c83290b3508be0d881511136144411743f9892a0d2c582422f845e054444d81b10f121e6415382db07422e340e2855d03d6143c1868720845f226c3ce4229890601240a88b99113608a41fc83650fba0d940d88483045e1f0437d85058a0a1bfa1fcc04902a22e6444d8bbf0b020fe437d8705054e0ca45e643f988a2081c41a809f07f200122c0c8250e16081c07c8329115d08a60d882290a230d943c4879d0f1e1416199854a84531e243cc879d05b60a9c1d08329045105460a884b980921af20a8c39d097e284c0a886c687f3083445a4163869612e20adc3c308ae056c0b1858108490d9e103848307f21414288842106cd054644d839d009212fc509856102a219ec388865306f2120c3e0c207076214bc5714711890608be38580f9040e0d944098381076214bc1174561885610c4216870e82a3242404f84bf073a284c44d804902a21e8c4288711106220ec10383690ac2142c57141519212027c44d81510e0a1c2c374832906f20da41d080f91189054624184bf073a284c56e8ad1106a0e041bc8813107e)))) (q (q (ReplayFast.packedGroup 6 0x23c50b49698122245248ec0dd1411231e0068968862b231c18a891c92d3005413d4119823204fa4acc06b010500260048b1a92a325443d080f30c19254607c80f10c7105f6221817c92970ce41c48be691070e844414163892a058a49dc4830b66118c5c44931897a0e4413f490b85d20c62484c1e91611241e1bf8901840a0ec22b9c1e90ae523be5b9842291cf10ac217869491c3110422481a8918f025404789c487fb11a41fe405d80ba0732462c383076122f6134852c916b022c454c089129922761c485b29127110c26e81a108c121a6134890681930824064486786f2231a098c4490261214621689509027111443347dd871a22723d3c38f1125146e25f885082370fec28d811a8f17120c5d546ef836a07122dac5b50949130e28f8969102625d20f1c07f03c506e60dc87dc80bf0f2413183e68003017c0004315812a0224498429f89361012066c2750f4d0086010812f019a1a0a0c4c383031109ce16f82e3016d08de24e827283a304cc4084039835e22aa010c039063e130c21f802105fe11d4379823680430334010843f03a21bac01c422b83b611fa0f9c22b128a0a7c48f4039887e00e4066802103a31bcc18a81a3004605b60f981d102d90c5621f86f308e60fa201cc039019a130c010843f01ae2b9c13a87a702562cdc37e42378986008406b80cd0205060613182e1060500e601c86c8815312645b740398986008421f858b01aa00e404f82bd04c22b641ae80a900e601ac18a878a8073008411b858b026600e4024835d115206043d9886912ea147c37748a98042130c2c580d500922bbc05b8ad905d60a72384c70910320e1c3fc4891814e0352434ca79138205940ae8a59022629ba432c3810d45217642e8a6113720584528485d90ba05640b289b490bb26c40ae8a4c815302a406a47b38d1e1054361475d887e1182378c0250071130e21f8237065f133c23042378346033601080cd02d30e5c07d80d6819b1374010843f019a0e6c269816903422cc20b4c4dd087e0e6c26980d7007605b40b481f303a32c8c329815d03a1033626e8021087e162c06689af09a604bc06b835d02d22cfc10a81f302da130c0ae81d10227044c0a94169846e006a066c58b004210fc0668169034204a40aa817e82d305a40cfc43f032f13742304169819a065c1ae858b167e0e741bb823902d2071458481b50de105a6261832f067205a40cf46f1810209064ac89ed0116285a066c197019a0b641198004832f1bac12041698406120409181970de2051c0b4419f833e1d92120c75d0b161374010813300721ecc1208b0904411ece1ae81e901a22d6c067475d8b1604bc024458b887e1f520cfc3310eb9033e42e89e5124e023c4e740218b1613743d980cf00420e5c0cf8027025e1fc2067c43f0736134c23a84770606303c0e3826f10c900862c584dd004210fc4348891019e134c23b81c5113708cc00d4891825e009c26e843f1122134c0ce835d042a137421f84d3012e0632448c39d00a121a63d9858b087e071c23d81b307da214c29347b38b1606c43d98c0f038e2196097805090bb215449d8095141d2156044808b1295214e0d0815502f9067e21f84dd0042134c2398037033e0fb400d8231046607cc0698b0b10a22bbc0258153134521460098afa906b20d4090c7dd02411fc616780508eef29244ba808f1449162e161858a8e331ddc38c458b8fe2009c2c580508fe310fc3f8883f91b60fb241ec48116ed20d60d7899e8b17162c413c47b10f5204e145896c8b1710fc3f8858a8eb7080c103875a90231f040e2480f8cca19b4107867a90170cfc5ec475d86761d723bbc1470eed1fc63c685268fbb12745b747d591b60fa23e0c1b3036a00623d3c2630e2d1e6e2408bed11cd06e60dc879a8a4f00a429344c389860cba3cdc1bb00311e3609786828f171ad435586c9037a1aba179c46505e51d361c183ac8e2f240c0e381b300311c463fc82a710711c261c083830fc91bf61cd8b848de70e5c43246eb865e0ce45f946838392071c0d781ee865f1f6c410832f109116ae19985aa8b5f0e5c443459b968a1a2a14ec3910539165624586aa8b1704bc1f64581872e16622a5c581066e152a2c0c78b06561de22b1cba71759152e192877a8a6b0ce435144c386720d04375440786820ce43dc42d98362071213cc2d904f10abe15782d9866e0c943df42af8f720cac406427990160cac3db415f8786242a076c48d0e9900f601e8049072e12fc0d881c701da03ec26f84d301ae057c07d84070985057e13c844a828b103c42940ed836200f402484bf02be136c2cd8535036200f40e3804902be136c2cd80ed05b22e641cb834d055e01241a681b1038a071c09188bd08de11e40a281d50f82103420d84050d1103b601e804902be136c2cd84bf036203b429acb5308de0b443cd40ed836200f40af82d90092136c2cd8b99038e0e5c1a680ed055f08bc18140ed809222f40d881c715da02ac26d859b09860abc2378145041a03b43d444c3872e035c013845b872e0e9e02880d681db120c07688410e32200c1be853485b312fc02484db0b3606c40e282d916a611bc3cd85af03dd086620d84170d15057e0af8049007a06c425f8219074e2d4c23782c50f350e9e0d881c700920e5c1dc80d706c3009c0284219858201220afc4bf0092) (ReplayFast.packedGroup 6 0x12a42d080c70ffa10b407740f5863e129c1c9838f07321c4405180f30fe6120418f859f0b4e168427e88830fd60d143d880c70ffa0f0c2168bb7120e048c07a40c787320ddc063837101862f4205fc41b017e1ff2051c2a7085e0e4c1c783990e2212041bb831f01461d0c484879d0412154c0c4818e81470e3c1bb839307321c440798ad711da169a01fc03f07261ad201fc5db007e028c34783450d55063e3e283451049028e079838f10ce1aba01fc399007e028c2168bd101861ff2051c39307321fe417d8377063e028c3fe83c3083603bc5db85b30246081407ac8770ec503be18f848d0e6220f410489090f11028e1cc838f0fe612041bb84d1017e031c1fb85b309f61194246848b17660db439887eb078e028c5de8762818f0e6410580c30df502fe20a83e7078e1ffa01fc481071e0ddc18f842f017e00fc063883b01de03cc45740ef871e082c061870a817f10bc05f40c7885e0fc205fc39306ee02fc15582ad04aa0104421870d018704bc1f540bf8902151427285a106e608243d0890916f500fe17d837709a20c7c05f803f08360efc1f386bc807f02fc20a841d085e120401f82ad0a861394262856b0846109c1d6818f01de03d4227403f885e00fc06188af06e621b407784ef07f6108a061c0c701860eb41b58567074615fc211842707f7063c22740bf885e120405f82ad07f6119425185b30b4e031c47643fb885e0fec45780bd0a090fee06380c3075a159456340bf885e12042a2854309ca16842ac856b06e6128c1d680bf08ca2b1a1f8c41b04aa0f0c48289b087d71344066883e8653152425a430b8616102c209868686171a2420c86b6828b103c35c405980b221340a2841b082a212a0a2c84d109e0f4c42681448613004c0068134850b08145f342838732284a124c44109b62b22120c13310ed08ae10780f10321077646d83ea839b096459341cb878e16220cac0f11569064e0968876831710d4601413b867204ea0b2c3a1065101ae03589bb136605644db4161848205844e3809912650586049808d123d0576278894482970b740cd414184ca26d2086c44707d904261ad82fe81d709941ad40e5840e1e2a050c127029501f609681c680df1124024406b80d6298c0b08a5280d705940ae8a4e80cf23d458740598f921f443e587d68013070445640039322265c4cc8003021224344cd83f3031603945b3400393122664001899107e6266a001c0030806266c084890d001226440a08993132e0164587898300d6020403740598212243412480670a7a1504149887f03960284273806100de26040ee807d1655000e0018985161a260c02c806b13210166084890d00120164037406b8212243400e81cd1325000e4cd81930212243403589910526000a035c109121a0024037806b0a7e2c8429d8080814303a40758a0880fb02844c6406f80c226044ca8989131608e459b88b280d7266c4c880670492264a033c293050500264cb8009130a004c03583f100cd01ae004810d13090026035897d00de073c004898c80df26444cd83fb00cd0026004898903962bf44c54009932a01ac4be80e913220c2c0ca806f09fe14ac0044067932201ac4be8067132e01f44c9410d80260c22037c3f5133101ae115806b00de085c4bf8993132e0d8c4cd8403130a04344c8400980120a12115c9eb002604fa0cac22b002604fc115899b032a261a115c9850326266a072c0e901ca03ac4be897f0f4a26320aac1bb00de08aa02cc0591315047e08f8154932b018c084890c930f270c4c643d587260c0a184c1cb027d0506184898d028227944c34309832a266a0a0c18f133504264c8810913320a844ca803513162cfc01983d5001e003402c897d061205045fe831b0d4904264cd8b3f0066260c01282a102122652504c97d03ba2632456c24d115927ae0ec898a93cb04644e1c1d513151e96596898a848f0fec12382848ee71e943ba820f0e951ba63a487a3041e1dca366c6e90d9a083c36b4945946a25140498a0a9183024c04c809b1385188610488c08c2301dc2ed424f881e1a3a016c47b038206cc0da824f005a0062307c60f0c420cdc308460f86560c9430749a38e6a1d9c107878e8edb1db43a0820f0f31148e1c188ae85eb0b5c19182f483f32af429181f8914b136c45248d791ae268a4ecc269137121be1c9834d10dd275e1a68b52931f1124569491788e211ec1ff4911811627aa47ac9090345046e488811a91830e145b443d593060f544c7476f888a1dba41cc44507cd2056221827e90270e641378adb102518ce217838b07610f2e3198385107104a61e58129102515c6105838507610f6e2b883da8b6b10cc460453981f60ef2281c2b50a05119e21688f4832312342da413b867e205202bc191039e015c09d4455889a115220fc46716bd0bf60078538845b111c09789168373111c1f4419b873209bc17e418583720062092c4130459042e0318185021600740ac819b083e04924e9c48b07422bca4e2c44507dd26e616e8b58936b0e6418249b184aa2c9a4d5c48507120ec24d0c9a1018202ec4d549a193420314514411b823626424d1c99513b202f44f2499f93aa02f44f0411b93c602f44eb4109931e26144c88109048e0a2408d497192e21aec362840b0d8125c64b886b908221ada4b8c40d082e1afa278c4f10136)) (q (ReplayFast.packedGroup 6 0x60437d8be505fd1d66224856c8c6318c41be861a8dc7082c37146e786fe1fba36ac1ef03a104fe09f868e883b107410082070da9107637382030eb104fe09f841d0d8d18761c483870c39243610582090c89106e5878402827f106c5c88883025604fc20145bf840a080c2df41f9828e07e2483c2b304ed2416223812f07dd23d6180823711db0e4c1ad48b387c622ca389c7130822237240bc02701ad1c4e21587128a03140440b83830fc514061c085008d3b1a74208869e8d231a441c585ca912b0e1c2e4413b81c2104409d40e181c21aca441c883112a233a2a1c54308221ac41c0869c91bb10c432748cf8d861044363471388621c4a20ac4150942166a20ac41d082a1afa462c95911ad22d62ed82090cf5084619c8210912b0b1c44a48b385f211fa44ac8830f65066e137889503350db656c83c906d9225e08280ce91072d2443f403d897e00f2403c32d0672201a3f0c207041217a23abc38717cd1b9625f82488d9f2cfc15146898dca080c3ab457f88722312156c2ad0afe081410586ce802f005c00881348d0f0e2c3f044ff89fe1a2427f868690ff2154163841a90fb11fc26582fe90db00bc0b64867841218ca3adc75b0ca5216e1688854800b2564002457f84120ab220dc41b0d1d011e00680470afd106e20d86bc90b311e418e47ad885a10bc3d6432f89a20cba3dfc3410f7d0fc619683f0905b0cb419f882c90ab1af4414c4170d8d0a7e19f832d1051061603f818483fb06dc0fe895903cd04f609e829e879b0e6c27142e785ce0f32429c25102461c2a427c2510ad30d0c2b4484d897a0e342cc478b84161e2a425c2030f15211e18f87d38fa62d4a3b0c7d305fd1d3e2708ad281df1d8438d876101de1d3a3b0c761041e1ca222cc4590079210619f8284907f13bc024483b870a162241ac02b157520961c789ac901b0b741e6480581e22bc2401c3030e220b8c170812d024e00623fcc8c711591fde1cd888105fe0b8c3f9c0b701a91f6e18185b305ba0d6a22cc31f07361bec2d98b53005625da0a4c20f01f2052422c47d786f2274a3e9c47d0ab9168e058830910ed00f6594803c8647122c19185a28aef048c4a0446583ae021a20fc38704b2107c23184650aee2c9a227c44f16bd1f2619c87c88fa312345f347cb891a1622344c40d0d111f262278b748f6b0c7c44047b180aa009c43b47a586161a2a3d0c1ed039104961e28124896f12dc3c4c47103891dbe097844711f11d0e22280ca89d3137c27447118cfa071a385c1c708fa222a37dc1c708fa0bfa365c23509a518f6220863c8d371a6c0e341cd867201dc0e646bb864a141a34dc47d16a51a4e1c7887c8d1b2bd41a7846f16a514f6226853c8cfb11f41814679925a023448c4183809611240c14651888e16ba1e0c54f0866102c1e0441f8872107a1e0c3c111b917de562888a88ab10ac22a45ed8d1a1aec20786c08b0b00ac2c245e18d96082c2f645df80e62fda2dbc26906a212cc26684cf112d16ce1cd83048b5b11b4237835110b50bd61c4807705e90c661c6839305dd086618c82190fa61ae218cc6c50f9a1a32068c0d1009202da0c2c49d06320c5c23a847d030916ae245854085db0d34175c393060908de55d8302830b08dc0c240e3897a11fc17682eb00310386198869e81b71b1432881990cf1036606c80e101b6039c51340d98b5603640718a0c8b572474503458d9222255a2c4c481169515262a4860087430e843df40e9954a29ac2108a9e81bf037c0748a1080b30164541457f81a2035c1c880b689eb0cc432c40c981920e1427a41cd870e096451681cc88cf120c233457d9242024c4e4456b886a10cc3fe4001818200022a4c5490c1915a616e88a08acb03f41de4559870a2e5a2a9c20f0a39152610785f48a8b279c45a8a108a87207c1c08846806700cc151411f88e211dc23e811e8a8312343a0453f873215ba29ec4370fed113e21c844e828b104c0a2403f873600fa01ec3d3007900060718000884f137c2134425873210920b6cb3102d905f60d0817c8a770d144394539871e16da090c1af0241143e221885286df12141b74505885a16b2203c08d10a909e6203827889ff106c5c3441f87060964198841e89f72db425444f1892a0d1c25944ef888615f2273c04909b311245d444c5856215d2248c39b137111660d68490889f0e1c5d04427872e14e2211c20b086e0dc21fdc4bd05be2ebc29b43f790ae113442c43f1867220321f5c5ab0b1a1ed41958804875704641d1c21f0b610dce1a78ae886db06bc41a436b8fb61f1c19387be861b23fc296415b89b2056a16dc26713890ab615685e10402177a156c207040617da0c7c20b04121b8207ac0f5031e1a4a155c013002e1f7c3b7827c831f1a6c07a82530d0d03d633e869a81df083c3bf40c7804e035201cc1af00721162051c5bb025e043201fc38f073200fc05180c701de0a9c4208347104903be01f86c9073200fc05180c7085e176c1c98347063e03bc26781ed038a11c425a40ef905a03cc0828799119e1882063c803068e1faa051c03f0bb60e641c78393063e028c3f988030ff20b6c1d080f30e0e1cc4186850f0ad2220a05fc1b50109028e2ed838f07260c7c35a80f30d5e0a9c1d083ab156d00fe24085db05f60e641bb84d1063e00fc05180f509161fac1a287b1017e) (q (ReplayFast.packedGroup 6 0xd9c33681f90ca5051e0a386668c2f10fc25081ef11f117fe1c988a50bfe185c47b435f8c3a0174250835f03de086c3748a808c3b123425081ef00ba128c2cf851900ba250409181c88c2f029401b45ff914a11d418145ef8c4e04ec37289108bdb1f2c29c86308bc7082410385e28bd3021c51245e58e062a6c3b54571886215c22aecb410dbe181c3ca855d0ae21e2c319879306fe1e0c1a6811d0f2104363f086168147240c051810d08f601f22dfc5bf01e22e0c3cf40e788ea039a1b8c47d06e1177e25f883e88db11b442c41498402052220fc331083d13fe27f85ec8bbb0c9c3eb40cd819a2f8a212c39b0df50aae1708424805b11f4016422b840208aa090c42b11dd039e23c8120801f003c155405781ce015a282c3870a090496247812483a307440e445bf8c1603e431a45b98dde02122b1c2050bb9158619c83410ef1150e2a1832d0ab9063e0c786088abb1b7c10586068aab182410287548a87081c104832d0bc914c631d82090f45148e5518aab051a25e2286ca8f12c60a34544450180ba20f224cc07d0e290c4e24c82dd068a0c4a172c69105ca158a264c4a1108d12e6398838b0be9129e385872f038d122e0918bbb07bd116e5608bf487970f2c1bc837f0c71104623e842506e10f5e3e5874486e32e043e043579406292404a89748647189c40286fe815b01741288265015a17bc3fa848d117d0bd6135822d9576275a09fc5ab0b1102b624083710b121434231848b091a0f5c39d405d90fe06e444a88cf027e21fc19180ad045a017405680491239072e1018652815b220c09f887f00ba190424680ad10de06fc22d83f1094e167c2a682f50bb502b602e8417027e21fc0e58917094210440f281bf06ae2f0425c80ad11fe00ca25cc45b07e2220c3208abd0b3e16742a6855509720bd610582f50c9912e62e885cd180a173a22dc5cb0416192a20bc5bf0dae170a208c1cb04d221a40ee84d1025608da191c87f110612840f7876f0942220c02e81ef05b21d6a079c4d10992177c23f40ed81da17fc10586d081db080c10285e881c318d4104879e80bb220c070805d0822197c441813f00ba0384076842b01e621bc19185310cb2195c1c381bf0a810c8e19c865881e7220c070805d0822197c44180f301c203b409f85310e560174215848106e2196419181bf0cb503ce076813f04d20174208842b01c2220c2408be30cba170432f833f01e614c42918656879b0e4c2714189867e12e2070c0e101db017420b86bc81c3062409f80e110d213444ec826917fa14c402e842b01da072c5f1812b1576187418f8bb1110615020f2c12b0f65062609f80e10a6203b4384805d085603b424083b10b3e1f4419c8ad70d31038602e8411027e225421580ed0d62123419f80e117ce09a41c28be30dcd04ee3b3878f15361bfa076c713027e21bc076889507e206fc19c869c81db04fc3e880ed0a621a8c1c3869681db225446740e18a8604ec5f3405d912a04fc44180ed01c20f3402e83c901da03841cd8895027e06244d2856104ca200a0c4c13f112a03b407081e50736138c14f86a70d662f9c0c483790d2a099434986ac879303b4070813f05b709a45f141e581c203b409f888309420d341cd87d30df62d4c17684df02d211d40f284d281c303b444a80e10d3e1984246833907921acc1c08ad705b62f9c2b0804b0b710f2619c813f05960b6e44a8661091a26943ab869481c3225409f82db0a620f2407085010e262f9c44a8883037e01720bac81702ea01421e4c88305b6128448b855d01da04fc11682db912a1a743308339091a1c4c16d854317cd0b6e44a8661091a0ce409f888309421c4c5f383870d2a099c41c82db088a11cc1e480cb0da908b607d81cb045a14c422d462584ce20e41ca844508e6134a076c80901da225409f826903ba04ac0998abb0c4a220c30e834500ba0c7c3898be68c4b0ddc181461d84d20c02076c8090e26225409f888301da1f8c31286e7067214c430e8be68fc7220c44a80ed10121c4c3f1894b0d391f8e4048713112a04fc2988827037e1f8a413c8950c3a220c0768be68e27225409f882711ce1c4c09782da904f14c41168bca901322542eb88271012225409f84810726138c3538ac30b3e18cc165869490132254330848d0d660e1419f8808904f220c44a80ed0bae1a7c19c8389112a20265f3842d0d71150624083710b4228ac2a08be6839704cc0e546e78bae10442ea46318c620e2c37347e3865a0ce4404419b888a066a3f0c3790c31187630e87e08cc3220c330473f865a1cea1f9c32d0e7d0176245848d0e7d0076546895f152e29544de8a93003a0fcc02e47e18fc60e2c31246d3868a21c21afc4a106bd1a260f7876e8d0f1a2410382010da5186e30d86868e7b122439e474b88f2222a186c47b036606d418646878d0e188a206c8830e9210343a546e38fc21b8c3054733921a209c2e246418b82082c32045c9885e172236bc20b0dad1cbe135825b0f811cae395872f070e1cca395c38307021caa432c8650d69247e23e831289eb13d43a3491d8ca6080c33645ef8bde0e141c5872e92230e241c587e48c370e241c3861a912b0b1c09f4827840e17aa0a3c1470c891ece0d981c68bdf17bc1c185f28d231a441c48894827f04fc3d941b9825e209c0dc473d8916123439e47ef8736) (ReplayFast.packedGroup 6 0x2764394414b90e61c920a0c33f06820cb418f85f10e461ce410482690f4e228439b847906fe22f41f9842b027d04ee38e871b0e3e04761c989d881c304e4089833f06820cb4056831f00ba1c8408e80e1079a1ca2070c7450be60384104837708ce0944438411d86820cb418f85f10e4604ec1c5837f0e5a047439b413b84121cfc216813e8273044c19c8139015a1cd2070c73909c61c92056c0ad01c2044c19c81410276084437f843100ba178c2468589094a16a4285859f0a4a17bc191881e8283044c19c8341015a1ee402e813b022603840568339091a0cfc0e9814102961bfc21882070b120b2c1728766829702b41bd414180921d9209dc113067202b43c7413982260c7c250820e815b044c070832d06820cfc056813900ba074c264848d00ba12942cf831f090204ec0a586f502821bb43af87ab040e01243198612828309a44ec849106ee1f2c10482070bcd04ee18f805d0e02202c3b48207086209a402485890f4e18a41bf8822827302b4089833f06820cb4070848d063e017409c8393027627643bf413b891a128424086df0ef609a445087a708f21e442968797094a1684107860706fe108a09cc05d0dc208ac21883770736063c2c440ad82260d04070848d063e01742508481094a167c28c820f015a04e42b4825110a21a3c371855f173214e431883b0827302b42508113063e083c246805d027212942d4850b0b3e0d0419680e10a86050409d868e8283149424087030bca18ac078863315e21fa4372882e82771284056848d00ba04ea056c4a102260c7c107848d00ba04e4252859f067e0d0419680e1015a1a3c02e855f1732050437187f507ad050624684a50b3e22fc12889b906ee03943e582090bcd02b6089831f0e02202c0c486290a8610c4072837f015a1e9c411413982260cfc1a0832d01c2123418f805d09421204252859f0a3204e410781410ad2094442887a2828315743bd41398efa1e4c2af8b010f0a063c319860881c30384097814102260ce417b848d00ba1284252859f0272074c28887510bf203c44d181908273044c25084810c0a15840ca86330f02099c0f78138832b04bc0ca40e18282044c19c83410f72017408981ab03a612340a080e106720bdc0e1848d094a167c24082090c660b2c3f241c380ba128431181f90bf106ae0a082d502250656288875082830384089831f028204bc34d414182260d04347848d00ba0504252859f0a3203842408195041218cc0d585690abe094442887fc8357044c196883100ba038424684a1027710b41e1813b159a06ac0e14195891a01740a084a50b3e146408981d301c20cb417b8195040a15a42af8251172621442f6420580ba128431585fb03f310b41af4195891a0174252859f0a32038417b83750982044c19682f7091a017431583c3032a2b320a0c1130682050425e877e8283044c1a0868f00ba123417b8113065a03840a084a50b3e146424082050c6607e42b4855f04a221443c341f981c2044c196848d00ba1e54216813b035a07e2102c05d028212942cf8519098208140fc83758ad20944428853083f30174250875306be1e520a0c60703f2182a070c1130422044c19f8341065a0bdc246831f00ba12041ba81d3094a167c070812f102612f43d588670c2503863e3848d01c205042af8b950f960ddc3fa8bb913710506252859f090218a431981410fcd038625084c1041203841af85fc86eb044c19f8341065a0bdc246805d0f261df425e83750f3d12f6097826901450dd62af86030f0a10bc2c483750aa90bde250878d05ed0dee1f8811285ef0bdc02e811303a60ce4250831f041e1d9c40d805d091a10b41bac3c3159a048c250851086bf0f0c1ba8acc85ef1284089831f041e0b5619c878e841f0e6c3b041d3891a12942ce8521040206b410781d301220642115c79313b21df20fcc84f117d04ee252859f09020f0c45f859704a207e2089c66505aa044c09d85ff00ba123425185a90a16176c0788af10ca504ee089842b05aa0d7c02e848d0946167c29284a103de17fc115861d05b218344d5813a84571234251859f0b42120430b85c50c8a243421182f706fe11141378673097a0ebc3d3411385aa044c25081ef06f60b6402e822a86f7044c33b42d5822617fc0d4867b05aa017425081ef14e2066432942d58cf6175c089805d091a128c2cf85250bfe128434f864f11ba2a6c45b866b06f614440d882d50d5917fe2ff835e8c03008c34145ff89421e322f5c1a70305175e1af84a103de0d9e2fb826303a10bde2e286330ce108ae2eb822b0cd50b560558aec83f30b54475419582461284341413780460722089c05d09420d7c089878d05ee07e41b3848d0946167c24082090c66136c11581950bd610c43e5837706fe04dc47845eb8c921b94321436780ba1234251859f0a4a136c2f5820708622a6c3e5837706ce18022f5c4a10f1a17aa1b3c4bf11e10bde02e848d0946167c2a684a106be044c3c683670c2e18342ff82f7086212840f7861d00ba123444e878e85ef1b6436e838900ee0bdc12982cf0db517fe02e84a103de0d7c089878d0c2e10fc2ff461d85b20ab230bc48d0946167c24085c50cea15c4322436785a207e625081ef022601740828951146d051e13187c0822712840f7835f087e1a241b38617022601745338147087e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a440188170fe104de00881ab00f316cc13c807880cf00441cd839706aa00441cd839707d601e2008c067026e07b400882ed11da0d7a008c13700ce004426e815b027607040ff82fb05f209140cd88f1165e006c2328074848b056c0ff813703da0d6c09d8011059e224c11741ff82b604ec015801109ba019c0ff82ff08ea0b8429f88f104f507fe2658067026e07a40f6839309a20c8c04381fe8277056c008813703da019c1228393038e21dc09d81b30822224c0a988fd072611dc22f891709fe01aa122c067026e07b41ad88e505fe04dc0f681e912060214268832306b608540ffc1f3019d056e00884dd026e07b40f4806703fe0e4c1818305157e11d4171831f0a7e23c4042868f09fe0dd439e815a83ff04dc00881ed00ce0d6c18084790a5a2afc264415f88ea0b8401580cb8a7e09ea008c68f026e07a40088013010a07b40ff812b0432041c12282fd02be0acc065832301fe1dda0afc067002207fc095824505fa0e6409b81ed0432041c18f82f902be0454214837f090e108a122c13703da019c122830509860e4c191424580ce07fc09b81e903da0044095835b072608641db8303157e0c7c009808506ea1cf42518245063107fe3d9801082b7128c2cf851902b500463478067026e00440f682630432041c0ff802b157612445a982ff0646133c16a449180ce07fc09b801100562aec17d81ed04c60864083815f0852070409a84490932121c18f837f0847128c2cf851909161af20ffc0670022240c472842303fe00645a9827105a507fe21180670022239412f81fe884704dc00881ed04c6086418f81c703d2240c042825103da0f3648b837506321cf425143198b4a13b42cf851910a21adc35c81250d49098e131805d06fd098e008806704c609d438b83e5157609bc083815f03ff2d4c169415f826e07b4033835b05f61662035c06b0ca5004600888e502be0c04033415f826e07b4008806706b60e4c388415b8d7a057c34b4011826e07b4033815b001a00440ff8301136a0c1418c82d283ff04dc0f6806702b604cc0f4800d010a0d6c10c868f076e07fc122c24506d724a4454893c848b0a3451089fd011229120ffca1d12d6022c4fc415b957623d209bc13702b607220cdc26315b1056e033815b005612f4122858502b7019c0ad83930921056e0e4815b00ce13740e1835b0646085429f824503fe00ac25e822e82b70f34033815b08460dac0cd82d286d70164191c32306d512f6131881083ff0f340ff8066848b09140e443cd86b6056e0ad8066848b224c03384bd084604bc1b984ff020e228c0bb868f079a016426f8244879b0d041e644bd897a03fc28a44c9835613fc26444bd80ce04bc211812d097a06ac27f84c905a6097c40844c98f4e132419184c289930dac1d08ab0897b070c1ad4491958a0c0a211c91703890c8e405832283ff2b1418041f7810a033a002c4650009079610c849080cf00ec0ff80670f420d6413c821503ca132403387a10d1e0d6413c821503ca13742118277088207da211c0670f420d6413c84c283ff079403387a106b209e421184dd0a1607fc03387a1097a0792285c0670b16079225ec27906b21a3c10a845f097a130a211c42302b907ee118814f03f5019e0118066899310fc0f940678a1606ac13c81e500ce10fc220827700f1019e033850b03561322285c1d306b1132613c821503e512de16c8220893f13740f684b683e721e407f406783ca07cc0f6835904f2019c26e81fe80cf07cc0f6827906b2019c015807989861a3a033c1f303ca06840338b5503da0d6413c82150382242422f8403093e132426180cf00f223142f488950c2907fe1218465019d05c60b881fe83e7108c0f944c9856215e2260c45d005e0eba25ec2b104ed124625e897483c3078413e41e580760792233ca25092225d20f2c1e509420d6402e827912ea119c25ec087144a12460458a0288cf07a40f284a104f20d6402e8a8287e7021c0674371875e0b0422540e987e603a4146837088472c242dc4245876e09121d0c7c507421f1a210c02b03910fce4b98953084225ea1ebc51f13b90f3619586a8877b137c11c83bc86ff07940ad86c886f7245c0e343758d52198c1ba807b14410dd635482810d810dc65568aa7084229b21afc0230de21c42089c25f02250c8e19e832b10550bde222856c85db008c37882e5838e11f418042d589860b4c115c2b30ad9056e115815a84cf2d443ec422b869e06aa0adc15b03da0b64484822082b703fc0ad420f889a20ca0f2c2af03a60d640f287bd0c2a1edc03b820f03d2021c393807b139d083e3db861500ee0d644f641e583a60d640f281e91042021c41b866300f6273c0fcc0770c7d07960fc81d306b2083c0f2876f05b2054c38c8a64841f1f34541420588261b020fcc6c503a707b40e1c78911f506ae0f68ae0832b291c2108a4a825304a4409419187060df41c5862e825309bc1cc8445057a009c11b81290099063e196870482970cb4418414186fe0df430c40eb910203ac3494131825e11240e3813108f62d92098c12f038e1c5c23d81308277060438882750e2d030e09387168147030c09780a310f6060413a87c082730bb417a81270d35044e1b881c481c309bc5f140ad815a044c19c87350272044c19f8341065a02b418f805d01c204ec0a0814b0726) (ReplayFast.packedGroup 6 0x7a022c35d0822071a01cc2b30989007e016802f047607b4008801f0e860bdc41c835d16fd007e016802f047608e40f6803903422b2c22482190ada0d743758aa1149225d4030801f047229241188a9501ba055c1548053138201145594039807200b4017823b03da0694167853f06b900e601c830903d202040178011047207b43478871030d014e15c82b70ae900b601681b9005e00b402a823b03da069447884c1007e0d72016c02f00220154016827706860bec034402d80aa00bc0168053034205dc1d782d280a707b4017802d03d22c3c11c83090806020427f8058805b00bc02a81ed005a068410c82d3075e05bc074868e805b014c01681c680ab030405d802f0a0602a426887d5025e0694164802f002207a426887d5025e069422881c102560ddc11c81ed0636053c0fd8b5b0d1e0154031829b052227f404a8a4480c7235c20b85c90bb20f2403140bb805e004401c80c104ee08bc22981a105a502a61de806988be0b4a031c4170225015601884f3067a0d0431b402f83da00bc0c68107113601745978167033a02ec2ec402f80aa00bc031874301fd018e07081e9161e00bc03183b701fd018e0f68069043200bc11e805501c207a400889130d1e03fc565830900c5022601581e080c7020411983070b0e02c40ba806280d300bc02a82cf01fd018e4ba8a79152a297c5128a3100c601a2017c05501c207040f68011005e04cc09584450b7a1d0c054835d0dd6065c1ab84150112166c1498a43012a27ea044c92703f21a8203cc36312e500be008802f0486137c0f6807906ba0b7402a80e115aa097c01584dd099a07040f485030112049c0bf80190232056c188847f08062be20adc1ed005e090c26e80df843201661b580590a89022610c8309167a02041b58059032a28ca03cc1ed005e090c26e821909be015400889130dd60d5a017c055058200ba02cc095011e2742017c23500aa07b40178ad504560d72017c0e1046a01540f6801112261bac01783090892118403c402f83da015400889130dd600ba02ac0550466006c070808900b201541db81f307ca030634780a38986147c14783d681130154119801b01c2004402c845304ee0154027823303da07a41db81f30112086418d808116b60c240b9868f07ae0002044c05500b20ecc1db80e10022114c02784df024607b44d68587061202c434781750111000653c8a3114de2a5450180011381022613b80f502f227dc4df80c1145d015602c84df04860384051812f002207b40e081e9161e04cc02a816d025602a4575830703a22ce45ad81e5075e0f94347808900ba081436240898a46037c0148089051a056c5104089811225320f2c31b0021074626f875c814707b402c80e1059208640f4801108a61a3c13b8123009e074418f80a316b61f7405e817883a307b4008805905921a3c10c845302ea0d5a0cfc5a315d9028e13b80a2830f05d4067417981ea174c2e583dd0b9d05d61a083370d41016607f81ed00b20d74375817502f2067c169417989fe0d5a0bac1ed00b20d74375821501c207040088175026604ac054c3c7015105d60f6805901c20b4c44983090dd60d7426e802f04850166169819f01c2004402c82d309ba110c230405980b20f620b0c03f10e103164968915018a243a05ec11b00620a344d0800302c202f44ea40a981520b9c00c415b8116056c0b04089862a05e40448939125e24dc49f8175121d05e6001891b1256248c4928175848e14ac0c3416193c20a344f1415b812a023c4e5828d1399044e41e85d881c300440f481c7036a11c423e80810639028e07a802880f308641ab4067802a09f202cc32f05a500e600881c708e2247a017cb1d019d00a6520896b011e2872008c03b002200e4014802f03da0164160835480b3044c2fb402f802200a40f6802f09d20e5c07d81c902ea05a2014c039002200a41ad80fb072e13a443183590bee2c2406b842111aa16040898178805300e4008835900b20384008803900b20d6c0b480290432041c15c858080b3004401c835906b605a402c8be30146149a02cc01100720d641cd835b01f6034c0b484df03d200a410c810700b2019c2a3822e80cf094410c8b5b063e071c1e6868e80b30e6c385880306c100e60d5807900ce079401c826103a100e6008807900ce07940898427064608540ad802b005209f400a824b02c200e402c416183ca16e40b041e580ce01e400881ff03d200440338029064608540f283b5047a0fca0f2c32303c9057e1ce88a7047a2b7a0adc06702be056a0ffc0fb03372c64453852682bf11143ea415b8022109413c85730052079209bc13b04ee0bf4212883505fd01e603c801080cf0044213802f85a600a600884dd00ce04dc01481ed005e10fc1b388fb097611ac2d7402f80ce004409b802903da056c1aa827709d200bc114415b827607b40e48113038a08bc23b8814805300441ac835b01f605a4010802902b60e6c06984dd0a7e097c453851b026a1c5a0adc39b01f6034c01088c702b608bc5858b2882b700840b4802905fa21dc28787f0826f127c09b413b87360e7413b413780ce13740088137004204ec212815f05fd04ee008802100ce137413c8277042a15ba09bc06700220e6c1ce802104ed019e09b8067002204ec0f685f706aa1304274413b80220d641ad870b01f6)) (q (ReplayFast.packedGroup 6 0x4401782d1005e137400880890942044c18f813f073606cc253888100a60bfc3fb80cd08ea151a029c4dd08820994567402f811200bc029831f084d014e08c80ed07a6269422b402f823203b4017812d024e048c0088089027e0e6c55d823709c609442d585b5094a167c28c8053091504fe1088113823203b409184a90b3e14644a0405388722002017c11901da022401783d301120464076812300a60c7c108839b07b216cc2d582510225014e08c83d300a603b409180890952167c28c83df04a204fc1cd83d902121a4c0d2413f823212a42cf854d0d4605b434b41198112067c09f81190b3e146445381bd047e15dc0c141bd8096263c5a1801a833f0044165819e834b027c35a86af037a1aaa0d0c2650b65067e04481190b3e1464008819f0aee129a0cfc1190b3e022402486a30d6a194c3368381109505d61ce80d304e62c4a08cc4a9094a12343a384f506760c9c394855f0e8102260568119011104fe165801082330afc008408987a61a5c02e80890336048c08c83c3027d046608c8746827f10e419f815081131a5c056813f0112215209fc13f091a066c09183c3164904fe04480110872066c09184b900c205d4093812d045a04fa0bac44b02ea21340d8819e833712840768682821b0644086411f823e00420a0c379028106262d685b682fb1b9422c40c9841203220b4c5a30165047e26f862482330f0c5da40ed80ba004407684a702d215cc0ca86bd0d460ce40d0869681db05a40088573032a12045d880ed02fa0694252859f10ee0464400861f0ec615ac480411990ee06540b480ed02fa15cc00881a5094a169c27e811f176210e4240857300220694252859f0336169c27e81c708fa0464397831f068a1a4c0c4862d0e9a17745b0419b8c7224043b8411f976218ec474884281db047c076417d82fa05a45d8857310ee1a5c21c813f0f92123440c862710821d9a0bec57302d22ec40ca87490c76210c24684a50b4e13f447441698022065442d81690022066c0be41a597da0c4c2d5417d834a02242b9819510ee1a8c348817d0e62200430f8763091a15ac19c828482fb1a4421c82590a6a13ea0b4c0fb072e15cc0b480d3163e2d6c02c41198232071a00ac0150e2d047e0be8877023e071a030c0610b1105b61c3825905e6113a076c57300ba1284076816c836713742ef416d82da069435186b5083e1a5a0d2c1950d79068620f844f091a1d1a0b6c0110336065435186bd0d2e199419c816c81db004425380ec83370d3434d40ed90ee03b20cbc32d0f7d06560ee8b17015a0044136825d0e2d06364698bfe827f17d439a81cd0672118c22740ed81da105c5cc85db0d2e19941c5848d00ba1622076c0ed027e06fc34884170d462f4419c879a827f03b4056853b002103b6364813f031a2e6407683f10b561a8c34b805d089d03b62d580ed0c36201c5f3418d838e04fc341801108fa1cbc388830106ee0c7c5cc84170a8104fe0e380ad00220c340c686911796105c02e813e831b11ec0da81b3002223fc1f684d10cf906262d5858917ce20a40a5408985a20042013c7f3004e02220c3c24d02f10606104855882ff2b045e04179822a0f42084c0c717ed030e401826b04b6030c00c40cd8736033408487f300a3014446580270e1504261848902819b0044066839b0fde0d140844177819a0d9c3f78be3038222ca090c44d054e04820bac5e10406158a084c12b026608dc55d82690211053e21b814e800726844cf8002818b033c4608919080e03120b7c393076e0c12018c11b052600c2030c46300c105b6246844e82cf103c02c415f8f5e0a9c3e1415b96b62fd20a7c2070b1d051e57583a282331cbc1804113853e16d40c4401d803a2a52085c52710f2164a07fc963147a02544f940e1812a27ba054c3a10151037628680dd12b60a4c54240dd85320a2c4ae40a993e228ec04a896080ab0374054805481bb2a144ad8291150d02ee13a814681530a5c144895c811301443f9408195322a44149896480e31074226868680df207440f4069820a120c2df88cc80c70e143f6406189062e2202fc0b117e901564af828d1519014e0298437086a10cc37b405380a61c3c21e87fa80a710e421d86f8808f0cb419f87e6808b11dc01181c6802300ec008401f8b1a2852008c909003e004429481c508fa11c418e403995b2017c2688180803f007c25f81e90442006a00fc039003e077c01c801f03da07a40088045076a08f40cd8445073a2f8c1ae80d316b60152022c039003e0e7431e80450476263c0d24045803e00e41ce81ed008e01841ae804502be0c24031806f0576014a031c01f00722b4c11e819a80c3011c0f68039003e0e7431e821900222c043758a7912ea057c044822314b2003c43b810b02a629ba02ac31707cd011e008801f005a07b41ae80c0807300e400f8011008e03ec1cb84df01a614240178877038e161c0384047803e00e416981ed004100e600f8011007204ec09b8277118e0d0c02340538a721fca023c01105a613742ef89ad180e164405b4039803e03040f68011005a0d7407d83af0072014c2258169008e05ec38b81c708f60cd2029c03903da007c0608011005a0d741d78371003e05a40bd8876807307b400f80c1002200b4164835c805f0d840b4402d85ba222a00fc02f0462006c017802d0072) (q (ReplayFast.packedGroup 6 0xd540438103019d00f600e800f011600440f7822904ee00ec34780a3063e09dc008808d007a1af2046c21b01ba1dcc4d1876d0dd20a0412b840f1539022e01d808b06aa004408281c7036a0214078408b8d1e003c00e824900f71a4435e81190d4501be2be8099011a24d2021c105015100fe33f86550d0203d403d83251435003e00e801103de003c01f80430056022c00b81e1026a045c037813b018211bc092408b838200ac093808b096212bc4c787f8811704ec09b813f131e12b42ab4043801e007401f801103de022c2f5804304ed022e0e381b508e211f443b813b0022030425884d301a2022c1aa40d182761a3413b82bb053a1fca060c4b30a4e135c059c10301ad00fe007801d002207bc01f80230d1e028c25880b30b5e0edc038817b0b2502ce1aa82d309ce2cdc0ba40718b5e0edc2c982b906c101ae1cd8802807f00440f7870b007600fc03584d710ee071c23881b509660214068406b87d60d54261403f80761c2c00881ef00d621dc077821b007e036413380f5151500fe1f58355007d01ae00881a9038e06d404286470d16195433786810616066442f400f803a00440f78071001e00ac0e0806b04ee07842ab8449095a0ac444c406b801e0704038802b003a00440f7868d00d6049c55d80c10aa20b4a035c01103de1a340158309026a021408b806b00df12c425782f9065101ae378850300dd003e00e868f018a01c4378801103de02cc13b800f00ce0214035805881b3135c565406b90ee041426b839515be01aa033c00d00cd01ae0a681a90a0601aa059c01103de1a3405940c1895e061a038c01d00e2030406c80e3010e0d5401183b7018a0162071c0870046230c3d2805881b301c4150801d00e2030406c868e81a3086c06e80d1028a1dca06cc0c506aa071c0da808501a30edc02c40c5828a0c2c35f40c1802207bc03884b1003a0d3c08280c100461a4c34782d30ada1d640b482b9017a0432060c01103de01c41a780b3838e022e20882d280e300440f78071011602ca05dc085033d02ce011801101e6004407e408b86020c142378081899e12ca038c01103de01c408281c7007606d404282e5002203c2038c4d70966013623881c6807f086c0778a95150e2954468895e803b00440f7803f003a10fc026893104521bcc0dc827f07362bbc293810301a1013600881ef003a00fc02684af00e20d540408133038209242bc408186aa10fc378825100220fa443b82cf077e140c1db8aef010a02bc040869102260162040c21b01de23642e3407185f602ec13a82f9116611fc43b85bb010e160c03a404d802207bc00e804d007d01be082806f12a2033c19580c5067a18a2037c1050115013621f827f09aa223409784b308e211bc378801105620134577814701820e7c0578216809b04bc00880391102013200ec03f0de200440f7801d01660c7c25884af03720ed40bb87df15de050c042800910ee086c0a980e300de02043b9876d0502199452e81cf144501be03780710d8e083c16b81830d2d02ce00e801103de02cc328813105a502ce00e803f002207bc05983e50b5e149c1698103163102ce46d81c707d211c44ef401d837200fc00e801103de12c4257831f01b20d540598133038206442bc40b380221bc41288877001e086c0a980e3016602042a4877313461db403b89fe816701bc05986c705ae083a071c21b0352099c077864714ae29a40ac8a748117171c4a880c4803b00fc00e887b025e111c3d981b10a06223a00ec03f0de200440f7808b003a0f9407182b1110e0414079c08701e1038e378801115de0b4c060c08510f203c200ec01103de00fc04581a90de221dc10d8503001e054c157885d0d9a0072059c06f055a2f3c36384f70712089a045c26f00871a34169403f802207bc482803f17c6010c25884af06aa07741da85af072e04cc09581c107c203cc0718147004d010e00881ef0366010c01180c08087004401f8be310ee071c10d81b5010a00ec0d280550ee6268c3b68281066e25b44fd808b143d00fe482801103de010c25884af0316077409981c1007e10fc29684790b760ebc1aa8693009b021c03a8147016500fe0ee812b02662414008803f009a03641aa83af076e0f8419480e302fe2b0410d80bd0a92037206cc34f02520b4a01fc011120a06a40ee812b02660444133803f06aa0ebc1db83e1010e0ca4071817f1582086c07780d91532296c53a89650a262a420bfc32901c605fa01fc03f046d010e00881ef008606ce26a88850a59010e0ee80230146010a0d6c21b0359067e08280f08087004448281dd026604ac0218267028e086c0cf41ad80aa15243b989a30eda0a0403b833713f5069610d826701de2a5c4fa8a8b05e219fa0cfc0ef055e2a5a0c8c445159103c6067854b1182183c0788678822700c42e585c30b9a17542e081ad0225062e01186f103b9052634286550cde19a40a4868083070e1c0c5411b84d21d2c1f340038006235c144811a821b1b1c2e6810d0ba9050624e8140821b104c08640db92e2036c0d483f714f905b6241857e82331aac08c86c2828306ec0f14119881e046209fc6fd04e20c12092c55104f60c02089c3210225046616b832111e50436086845482270b5c247836e821b11a409240638322018a066c2df0549018e086814100c5014e056802f80ba) (ReplayFast.packedGroup 6 0x9c0298883010210ec0ab802d0b3e146402480a4805f01ac2ed40278876055c013808903362ec4441812300c21ccc0338416804f055c1e980b90d6a009c3ff8383005e167c42580490ee900be56b833f081a12a2013c081007a1ad4040843b02ae0f4c42a802704a200b42cf851907be1a5c091816d01da21dc3ad402d89520c7c580882c804f0f4c42a80810d6a0e6c21d81570b661c2c0168693063e048c1848109177e009c043893b013e167c103802f0ab61e741b487988173020421d8bc910a62222052c39b07a61a0c09183df04a216cc05287da81171d6c02487328103014c48480530102081c33d4081835e220c432843b169e0182035c0b9011210ec105888300d61ad403fc33f107901ae1c286b4806f0b7424e81af006e0d14035847310f901ae58b81af011600dc369849d05ba04541a28187117601fc4564037806e2c5c0458081035e127416e806b016e061a035c06b00220b7424e81af01162c5c01b8081016e061c2b48105135205e41df812300460aac4388693063e13fc4a88005148e1f3c3d6815102bd02de27f8023020d00de58b812d035e00dc24e80d70eb2036405b807f03ce11241cc81410d96020422982c309c1036601b81af1019035e16e81af006e22ac045827b060600dc0d782dd1156022c13d8160816f00dc0d789a9035e07140ec846c806f2c5c239849d004600dc20281d50035026e01b8b1d0035022e0d7887a81032c0c1a3849d010100c63bb80310115003605b800d018223fa012c305004a2e12045c93d01362842023c82d063e0fc402380d705d5011e02383f1105a022c0cb4047885a011c02e80d90b2a162206cc18f00a6081c484832d0f31011e1f887b5008d035e0a58269032d011e02386af06fa0cb43f54047808e0b2c0cb4047808e0f2c18f888110c9011e432831f1102202c432833f063e0cb4411837d0342011a068c34706a20142066c2010aa502d61c982f50609029e44184a48027062405a4005800a029a006c00d002501a61258068819711740d340c5850e0312061c39b018502ee1be80ba81830f3c09e40bb885e1eea05bc6cf17f902d61b381eb000602c658184cf09e102be02c81d701fd02ae3a782d2815312fc4638008814f2914520828d129902961cc834d068a0d44253830901d602dc5ea40979282048c58b402f80ce00ba049c0110d050246146868e811b1ea442480f70c7d022e1a68138810f2154254406d81962e9201fc1950d91004e009818480670d2c0328495098e00fc00682e9121601b423f81c707c600ca01fc065099a00fc59f83ef07d209b42dd403f86960a8c12e8065099a2dfc01f407b892612ca038c4350c4100560c981b1014e22440b8801480df046c010406985f209f2033c1e905b1018e1b2805f8e0e000c16c4055825e0652028c1eb0005013e0db818d03f9010e249849709aa000c25a403f95b20fa201ec05d00a6126c161805307360f4c25089090d0600f418483fb004e12fc02482c502f900f6250805312121a0c09181af024e01ac03e8abb04a22bfc18f80a5020e11fc1df83db095100c6048809312990016002828b0532252200ec0050d1d003e06788c1001e101c04b892c801f23044b489188007000c20d837b0005001651f8293128d000e0088003097e086c00d4003802207bc00e800f09aa00c40018229000a13bc1cd822f06120c14349834f0bbe009a002c00300620704007801d002207bc01e8005095e010c1aa4005801e00c400881ef000608a400e82770046028c01e8005001e00440f780030452007413b803e808708a41cb8b2902120c2400b80ab05de05e201ec00f006200440f78003007a0d545948070807b003c018801103de000c114801d04ee008c05180030062003c00e801103de05241148277072e2ca40848b5b007d000e01881c1002207bc00784d5003a000c01e84af0086013c41283fa809f004426a8bf508b602c408a8af70651010e01e800f003a0d54124807b0d1d00f60018031038200440f7800f003a00f414188810086231c02f4043806200f444080110006070422d8300807b003c00e801103de00f413b82b1142500f600180050062008c008819f0062008c051800f0492000c002801d007d000e01881c1001e007400881ef000612bc01e802b049a155c141827a807b008c008803d0d260d3c08280d1008500f60118011011a1a3a001c031004600440f7800f09aa0074001803d0506220411788c7135a02141c98043020a01bc060403d84ee019c12480ba800700c4011801103de003c01e828311020c0417582e3020a02d4021804f0006086c2a48054808703bc10d8042807b00c40118011007a0fac0d6810501de086c51c80e112bd00f601880230022003c00e8249035a021c01f4031802207bc00784d5007a00c411484ef084a0d3c1cd810300a2035a018c03b007a1a3c00881ef001e135400e808b01520c7c43b80d905f626b41418503118e021405780cd00c6086c156810500b200c42a4806912a22e6445785d081b321dc008808b020a1a3c00e80d1810e086c06e877302ce1ba2054c0110116041401e801d05ca02a4060855105c607da060c8c703ed02a601e82e510ee1a3c008801d0182154417180a88183231c054c08500dd022e01e801103de0d3c34d406f843601bc195876c807b004401d803d07d6)))) (q (q (ReplayFast.packedGroup 6 0x264010407f8e0e006203ec2bf0096104400181c480f30ff422a4075929a29040488a4480e706c40c088610191012e0588018803701cc00ac1b1097e11241ce804b09b2064c448801500360afc000801109c2125425584ad010a00ec081815c80e7136426a801880df2804502836313b5002e4bc80791285001e00c8707003201bc005849316e2100c239800680df2afc005c01900160b1c005802d049e1b0a016c0170d79002e3638451001600b4169826f061500b6134802c8017002c1348067005b00b435e406785a21b1a005c00b116201441b9402f805e1b1a005c00b005e019a036c2930d1d01ae145868e80d30a643474061866e1a3a02ec2890d1d016e14a868e80b30a04347405588321a3a029c3910d5d013e1c786ae809b0e34357403d85422cfc0268b04805709543474005800a1a3a005c00b10ad0066364800b80a6013c1d280190092017424086530bb610c42b8820b1076167c246800b0cc9006602c8019009e0e940158055007a0afc02e84171762194c34b843d00fd006600c86bd0cda01540e58055009e0e9443286a30ca60cc42188500809f013c35a80ad00b219ec16486c700aa016c5a486c280b7002c2d284eb110614f4329404f809e0b2435a404f8d6a013c029c01900aa1af2027c04f00ba006435e802b0d8e0654099811d0ca61a8c21b83390952167c02985db041626aa029c0fb072e0b2c1d3404f8056013c15f834d01da016409580b4809f0fc402e8053009d016600c86bc80a7006435e81330329013e254859f0a9a006435e86ab0d46237c2ed839701f6047c1d3401980a6220c005859f0a32025a00ac0a1002a0062023c2530d1d011603b88df064a027201fc1270f6500f616d802a8073005c169403786a2030c1718afe805f104c34740038002000a015c011000202b2013c3c10a0d00865578ab106c628c200dc24d0579005e0e9801b002e068a00dc43f09aa118200bc12f0b15003625889748017002c2ca80a68017006c229801b006e220c254831f002e0084006800a8043220c19f84a8802f220c25480a70912005a00dc8830a6a12a200bc33f1089003600680008017210c013870c80131b1c5b1865280031a3c000800900162c240f5801b005e00e2005c00b004200f400b887506d9005e584800b0012006c015800103d60edc01f8017004200f4035802f035e05e41878058807f0084584800b00360024015800103d60ebc035817301d100f6584801b001207ac00083590726200c01f801100362c240f5800900d600041ac86930726002c015802102de0ebc00280cb015e016458a80d3166a02f4471803c807f006c58481eb001201ac0008359005e00ac027820d02de02ba017c46f093a00ba01ec9e9012a255201cc40307fe076423c846d005f0f541ac402b961207ac008860080430004022821303ea008414482148043132c23a8b0903d60004010830306b10086235847510ea026c18e40098012006e000800b0046028a005c0611611002658481eb00020d6c1ae803706b60d7456a82dd0606004416981a3065d00060d781c50002006c0ec840280031c1c0d781c7035e008400486f1018a041c00d8b0903b609340eb8011005622e413d83990002049c3ac8449170a0ebc270400180561bc40628107002206a429b8b3d07f601a416e85b1162a0ad4000804701b50026383800907c600fa004c021161206bc0e386f100361c1c0ec800b02aa076c09580088043006c0d78497005e00fc0e2812b07c6004424b802105921bc40d781db007a02344418107007100f60ed812b07c6004424b80210592041437881af033a00e60aa88ac805f125c378801b035e13fc0838b0903b609340178ba5038d00be00d8b0903b61bc424b84ff020e06bc017803705ba0b340e3402f8de213fc083824d0022256401781c70736031c03684db17a900be27f86f1002200bc07e803906460d5a01cc39309b61592017c35b059e231c041401b962e1bc400d846f08d600bc01c800f0022040c43c8b53120d00e658481eb0036126c01784ff0de201640088b36805f04bc1f28b0903d6006c24e846b0de20044017803d0072042c055403d961207ac00d849b093a1bc41ac82fb06b622641dc806b00b100e6008857b001d00be0f58011059200841ad8323112d006e58481eb0de206bc008802f07c60f94097803d03aa006c23f84c70016068c230401b805e04ac00886f11612006c0f5803907ca11d4073886b00120d6413c807305620ad406a857b019d00f600d81af007900e61f283e3005606bc01c803d961a079a01cc12b03d606bc0ea8039157601d423f8b2f00de002a017c1af00362c240f580b7117200ac126827b09fe1bc4008802f0a6e01a416e82b30ada00f406d84e1008e0eec3bb403d859e0c8c233402f835e02dc45c802b049a09ec1cc8037024e11245c283af06b5006e01586f1035e01f400d82770aae0ad4436401b80fa006c01580c10269006e584807d0de206bc0088127005e02a446388ad043a006a017c1af005e02040ea803d08e6102201ec20d03d600dc2a8835b0892092402d803c810307ac01b855106b6112400d824900b6037a03ec3e307fd01ae44188570826019e16486c680c307ac049403d843202ba017c07d157500b620586c2801711ac239810700ba10041fb800a804f014c48484a1005e) (ReplayFast.packedGroup 5 0x3e403f866505520e0c21c80cd0cda06c41d5815b0006022c32980490a3a176c08287b10082269c0e7899c8007003400c867b00021ad41c1807f0cca120c07c8439019a19b40d88005000600dc3518333075a0ea42b340038032003433d80010d6a0e0c03f866501f2033433684bf102a1b1c0d8815b0bb60414039807100ee0c7c01f800f004a1a8a000c019001a000c35e8021002a1a5c0058001003a00ac02880050022012c40786a304ee0184543401d8032007434686a2803b00640b586c3002a000c35e8697070e096400e86ab064a009c033401d91620062001c019001a008426b801700f61b0c00f818900661a8c355822500060c9400e401f8032005c26b802100f61b0c017801f0d46012c355848f00b21b1c11283c500f1007e006801909ae008403d86c3002e00bc36380150d2e19ec2428387044a0f140a78121003d008600c83490d560d3c35182d706a60c7c00a869700421af4282824f00aa1b0c02186c68043003400c80150d2e0d3c351838706921aac1a980470d76153c27284f9090a135c33d85170176007e329810f009a142200ec009035229ea00ac2cb0032003403e86a30002002c26b80610076014400280110692203c10a8acb002a1104470800914e5005600c800d00020014407800b00a20d2400880190076018410a89ef0b5e1842001c019088e135c0058003025e0d4c446400d83a60062005c0190e0e12dc00c8015001a058c00581c8802b0044006803b12ae29fc0368a8080230044002821a801b00640e1807f05b2203a000c01909ae2c1c1a980008017071405f8b3f003d001600c805f0032005400681b100220004458815b001604144a8831b05b212c400282b3056226ba00ac01900be006400681b10022000402588b105a6008c0808017007a056c4a880f5003a00a2006c01903620044000806302b6002c01088b105b200340188015006a040c014806d113d005600c8021116212fc1148015009100d600c8021092a018c0d884bf006900c600c801100c606c4000815b0016008445882d9001a00e4018896a807300640088063036200040ad800b004222c416c800d075607c401c8031129e24dc1fa8103043e251c4ad81cf00ae03e432e40398032004403181b10002056c005802111620b64006803112cd00d613b82410af100c600c80211162018c0088023073a0ad40594023803200e413b400d80460064006805b00d625b42588030801b00644b7805d001a00c6273803901e9008e128806901222884047810300e9008602f80188017008c43b4007803206ac1cd8393020a012c02784cf096611bc1808035000e00c44ac806f0016)) (q (ReplayFast.packedGroup 3 0x3433d80010d6a03e400186bd002e1b1c008865315e214bc21b8207035200242ed8105070a23241d84011800606e435e400f801a000435a85db070a041433d80f900fe1994336821b101e23340664003801a19ec00086b501f201fc332848300061a5c03e8865001e004421680cd003619b2008c00d0032003c00186970892000435a807d0d46219433d80f900fe19942ed88b5020a011403b86ab00221b1c1fc803b033a09fa008c00d090603e403f84330a3a01cc407400f8032003400080030d2e01f443284830cf61ad407c807f0cca194c21d80cd0cda12fc50986c715e203942974003801a120c33d80010d6a) (q (ReplayFast.packedGroup 2 0x2600c801708561b1a002c01900060e7434b8005086a10e401686c6800b003400c800300a60e6c35180010d6a12141ce869706ee133c33d80f900fe1994066866d000a0a9c0b280650d55000e00680190cf6000435a80f900061af400b86c70022194c578853309fa002400986a310ca0ccc5a340098032) (ReplayFast.packedGroup 1 0x6001435184850001001600c800b01a2001a000c00d000a002400780010bb619ec35a807700e50026004842d0d79))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19247 : (runProg 6 (evenMask 217) (s19247,get4 s19247 0) p19247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h94 h103 h104 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19247 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5751 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u62 Z1504 62),(R (R (R Z7161 u74 74) u101 101) u116 116),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2661 u116 116) u119 119),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z6036,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1773,(R (R Z7739 u28 28) u116 116),Z1773,Z1773⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5129 u20 20) u84 84)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z6632 u99 99) u101 101),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R (R Z2186 u74 74) u122 122),Z3425,Z5278⟩,⟨⟨(R Z1127 u94 94),(R Z6886 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u62 Z2360 62),Z3805,Z5598⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5788 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z7276 u99 99) u116 116),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u53 Z2735 53),Z5012⟩,⟨⟨Z606,Z6180,Z606,Z606⟩,⟨(R u104 Z1862 104),(R Z7813 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z3071,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z6739 u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2244,Z3572,(R (R Z5442 u63 63) u127 127)⟩,⟨⟨Z1223,Z6924,Z1223,Z1223⟩,Z2402,Z3860,(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5837 u63 63) u127 127),Z267,Z267⟩,⟨(R Z1655 u94 94),(R Z7466 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u126 Z2812 126),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z657,(R Z6272 u101 101),Z657,Z657⟩,(R u104 (R u103 Z2058 103) 104),(R u62 Z3192 62),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6764,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u12 Z2262 12),Z3651,(R (R Z5480 u63 63) u127 127)⟩,⟨⟨(R u90 Z1316 90),(R Z7032 u116 116),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u57 Z2509 57),(R (R Z4906 u20 20) u84 84),Z5680⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5968,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1744,Z7639,Z1744,Z1744⟩,(R (R Z2926 u116 116) u119 119),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z6440 u111 111),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2117 121),(R Z3315 u127 127),Z5240⟩,⟨⟨Z1082,(R Z6853 u111 111),Z1082,Z1082⟩,Z2304,Z3741,(R (R Z5531 u63 63) u127 127)⟩,⟨⟨Z1389,(R Z7074 u74 74),Z1389,Z1389⟩,Z2593,Z4924,Z5711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u62 Z1516 62),Z7179,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2665 u99 99) u119 119),Z4984⟩,⟨⟨(R u12 Z547 12),(R Z6092 u111 111),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1820,(R Z7774 u116 116),Z1820,Z1820⟩,(R u57 Z3020 57),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z6672 u101 101) u119 119),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2198,Z3447,Z5289⟩,⟨⟨(R u7 Z1137 7),(R Z6890 u74 74),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2367 62),Z3826,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7299,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2772,Z5022⟩,⟨⟨Z632,(R Z6196 u28 28),Z632,Z632⟩,⟨Z1924,(R (R Z7828 u99 99) u116 116),Z1924,Z1924⟩,(R (R Z3097 u28 28) u64 64),(R (R Z5163 u20 20) u84 84)⟩,⟨⟨Z897,(R (R Z6746 u74 74) u116 116),Z897,Z897⟩,(R u12 Z2249 12),Z3610,(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z6937,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,(R Z2477 u64 64),Z3864,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5852 u63 63) u127 127),Z291,Z291⟩,⟨(R u1 Z1672 1),(R Z7484 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2818 126),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z675,Z6305,Z675,Z675⟩,(R u104 (R u103 Z2064 103) 104),(R u126 Z3197 126),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1044 u5 5),(R Z6786 u99 99),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2274,Z3677,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z7044 u74 74),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R u121 Z2541 121),(R (R Z4910 u20 20) u84 84),Z5693⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5984,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1752,(R Z7659 u119 119),Z1752,Z1752⟩,(R (R u57 Z2948 57) u61 61),(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6468 u99 99),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2125 121),Z3326,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1098,Z6859,Z1098,Z1098⟩,(R Z2318 u61 61),Z3760,Z5552⟩,⟨⟨(R u90 Z1421 90),(R (R Z7126 u74 74) u116 116),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z2608 u116 116) u122 122),Z4931,Z5719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1574,(R Z7200 u116 116),Z1574,Z1574⟩,Z2671,Z4993⟩,⟨⟨(R u12 Z553 12),(R Z6120 u74 74),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1827,(R (R Z7781 u99 99) u119 119),Z1827,Z1827⟩,(R u57 Z3034 57),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z6715,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2225,Z3501,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R (R Z6894 u74 74) u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2384 126),Z3830,Z5617⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5806 u63 63) u127 127),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1637,(R Z7393 u116 116),Z1637,Z1637⟩,(R u62 (R u53 Z2781 53) 62),Z5030⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z6232 u119 119),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u104 Z1961 104),(R (R Z7849 u111 111) u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3116,(R (R Z5173 u20 20) u84 84)⟩,⟨⟨Z909,Z6753,Z909,Z909⟩,Z2254,Z3616,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z6955,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2493,Z3874,(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5861 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1712,Z7518,Z1712,Z1712⟩,Z2878,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z6328 u101 101),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u104 Z2073 104),(R u126 Z3207 126),Z5229⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6825,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2282,Z3713,Z5511⟩,⟨⟨Z1359,(R (R Z7051 u74 74) u116 116),Z1359,Z1359⟩,(R Z2556 u117 117),(R (R Z4914 u20 20) u84 84),Z5699⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6000,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,(R (R Z7695 u28 28) u116 116),Z1756,Z1756⟩,(R u121 Z2957 121),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z6512 u101 101),(R u12 Z770 12),(R u12 Z770 12)⟩,Z2151,Z3376,Z5258⟩,⟨⟨Z1108,(R Z6870 u101 101),Z1108,Z1108⟩,(R (R Z2345 u101 101) u111 111),Z3776,(R (R Z5571 u63 63) u127 127)⟩,⟨⟨Z1447,(R (R Z7142 u74 74) u111 111),Z1447,Z1447⟩,Z2613,Z4957,Z5729⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5773 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1580,(R Z7265 u99 99),Z1580,Z1580⟩,Z2678,Z5005⟩,⟨⟨(R u12 Z561 12),(R Z6136 u74 74),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1834,(R (R Z7796 u116 116) u119 119),Z1834,Z1834⟩,(R u121 Z3058 121),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z6733 u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2239 u99 99),Z3531,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z1197,(R (R Z6899 u74 74) u116 116),Z1197,Z1197⟩,(R u126 Z2391 126),Z3840,(R (R Z5624 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5822 u63 63) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1649,Z7457,Z1649,Z1649⟩,(R u62 Z2789 62),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z652,Z6252,Z652,Z652⟩,(R u104 Z1966 104),(R (R Z3121 u116 116) u122 122),(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6757 u99 99),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u12 Z2258 12),Z3642,Z5474⟩,⟨⟨(R u121 Z1276 121),Z6988,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2499,Z3878,(R (R Z5671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5872 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1729,(R Z7562 u116 116),Z1729,Z1729⟩,(R (R Z2902 u40 40) u64 64),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z6400 u119 119),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2089 57),(R u126 Z3303 126),Z5235⟩,⟨⟨Z1077,(R Z6844 u28 28),Z1077,Z1077⟩,(R Z2292 u76 76),Z3733,Z5518⟩,⟨⟨Z1375,(R Z7064 u74 74),Z1375,Z1375⟩,Z2582,(R (R Z4919 u20 20) u84 84),(R (R Z5706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z493,(R Z6020 u111 111),Z493,Z493⟩,⟨Z1760,(R Z7728 u116 116),Z1760,Z1760⟩,(R u121 Z2961 121),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u12 Z777 12),(R (R Z6568 u28 28) u119 119),(R u12 Z777 12),(R u12 Z777 12)⟩,Z2164,Z3385,Z5265⟩,⟨⟨Z1118,(R (R Z6881 u111 111) u116 116),Z1118,Z1118⟩,(R u62 Z2351 62),Z3784,Z5588⟩,⟨⟨(R Z1469 u61 61),(R (R Z7150 u74 74) u116 116),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2631,Z4969,(R (R Z5737 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5752 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u62 Z1509 62),(R (R Z7168 u74 74) u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R Z2662 u99 99) u116 116) u119 119),Z4980⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z6040,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z7764 u28 28) u116 116),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z6652 u99 99) u119 119),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,(R (R Z2187 u74 74) u122 122),Z3427,Z5279⟩,⟨⟨(R Z1128 u94 94),(R Z6887 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u62 Z2362 62),Z3806,Z5599⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1606,(R (R Z7277 u99 99) u119 119),Z1606,Z1606⟩,(R (R u53 Z2740 53) u61 61),Z5015⟩,⟨⟨Z609,Z6184,Z609,Z609⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7815 u111 111) u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R Z3092 u64 64),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z864,(R Z6740 u74 74),Z864,Z864⟩,Z2245,Z3589,Z5445⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6925 u99 99),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,Z2405,Z3861,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5842 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1656 u94 94),(R Z7470 u99 99),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u126 Z2813 126),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z660,(R Z6284 u111 111),Z660,Z660⟩,(R u104 (R u103 Z2059 103) 104),(R u62 Z3193 62),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6777 u116 116),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2269,Z3671,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7038 u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4907 u20 20) u84 84),Z5685⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5972,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1746,(R Z7641 u116 116),Z1746,Z1746⟩,(R u57 Z2939 57),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z6448 u119 119),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2119 121),Z3318,Z5241⟩,⟨⟨Z1087,(R Z6854 u116 116),Z1087,Z1087⟩,Z2310,Z3756,(R (R Z5541 u63 63) u127 127)⟩,⟨⟨Z1391,(R (R Z7075 u74 74) u99 99),Z1391,Z1391⟩,Z2596,Z4927,Z5714⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5759,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u62 Z1520 62),(R Z7192 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2667,Z4985⟩,⟨⟨(R u12 Z548 12),(R Z6100 u119 119),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1821,(R Z7775 u119 119),Z1821,Z1821⟩,(R u57 Z3021 57),(R (R Z5135 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z6708 u111 111) u119 119),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2207,Z3456,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6891 u28 28) u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2368 62),Z3827,Z5608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7300 u99 99),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u62 (R u53 Z2774 53) 62),Z5023⟩,⟨⟨Z635,Z6200,Z635,Z635⟩,⟨(R Z1945 u40 40),(R (R (R Z7830 u99 99) u111 111) u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3103,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 Z899 90),(R (R Z6747 u74 74) u119 119),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u12 Z2251 12),Z3613,Z5454⟩,⟨⟨Z1235,Z6938,Z1235,Z1235⟩,(R (R Z2479 u40 40) u64 64),Z3866,Z5656⟩⟩,⟨⟨⟨Z293,Z5854,Z293,Z293⟩,⟨(R u65 Z1694 65),(R (R Z7488 u116 116) u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2821 u117 117),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z680,Z6308,Z680,Z680⟩,(R u104 Z2067 104),(R u126 Z3198 126),Z5208⟩,⟨⟨Z1054,Z6789,Z1054,Z1054⟩,Z2276,Z3707,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨Z1341,(R Z7045 u74 74),Z1341,Z1341⟩,(R u121 Z2542 121),(R (R Z4911 u20 20) u84 84),Z5695⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5988,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1753,(R Z7665 u116 116),Z1753,Z1753⟩,(R u121 Z2954 121),(R (R Z5112 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z6472 u101 101),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2126 121),Z3335,Z5248⟩,⟨⟨Z1100,(R Z6861 u116 116),Z1100,Z1100⟩,(R Z2319 u61 61),Z3761,Z5553⟩,⟨⟨(R u90 Z1424 90),(R (R Z7128 u28 28) u74 74),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4936 u63 63) u127 127),(R (R Z5724 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5767 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1577 u63 63),(R Z7246 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2672,Z4995⟩,⟨⟨(R u12 Z555 12),(R Z6124 u74 74),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1828,(R Z7783 u101 101),Z1828,Z1828⟩,(R u121 Z3046 121),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z6716,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2236 u99 99) u111 111),Z3505,Z5304⟩,⟨⟨(R u7 Z1148 7),(R (R Z6895 u74 74) u101 101),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2386 126),Z3832,Z5618⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5810 u63 63) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1638,(R Z7432 u116 116),Z1638,Z1638⟩,(R u62 Z2783 62),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6236,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u104 Z1962 104),(R (R Z7851 u116 116) u119 119),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R Z3118 u116 116) u122 122),(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z6754 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u12 Z2255 12),Z3618,Z5466⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z6957 u116 116),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u104 Z2495 104),Z3875,Z5663⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5866,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1723,(R Z7520 u116 116),Z1723,Z1723⟩,Z2882,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z6340 u111 111),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R u104 (R Z2082 u72 72) 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5230⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6827 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2285,Z3715,Z5512⟩,⟨⟨(R Z1364 u28 28),(R Z7059 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2560,(R (R Z4915 u20 20) u84 84),Z5700⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z6004 u99 99),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,Z7701,Z1757,Z1757⟩,(R u121 Z2958 121),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z6524 u111 111),(R u12 Z771 12),(R u12 Z771 12)⟩,Z2157,Z3378,Z5260⟩,⟨⟨Z1109,(R (R Z6872 u101 101) u116 116),Z1109,Z1109⟩,(R Z2346 u101 101),Z3778,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨Z1450,(R (R Z7143 u74 74) u116 116),Z1450,Z1450⟩,Z2619,Z4959,(R (R Z5731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5778 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1602 u79 79) u127 127),Z7268,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2680,Z5006⟩,⟨⟨(R u12 Z564 12),(R (R Z6148 u74 74) u101 101),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1838,(R Z7799 u99 99),Z1838,Z1838⟩,(R u121 Z3059 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6735 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2240 u99 99) u111 111),Z3534,Z5431⟩,⟨⟨(R Z1203 u20 20),(R (R Z6900 u74 74) u119 119),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u126 Z2393 126),Z3854,Z5625⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5827 u63 63) u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1650,(R Z7458 u111 111),Z1650,Z1650⟩,(R u62 Z2790 62),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z653,(R Z6256 u28 28),Z653,Z653⟩,Z1969,(R (R Z3123 u116 116) u122 122),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6760,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2259,Z3645,Z5475⟩,⟨⟨(R u121 Z1277 121),(R Z6990 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u104 Z2500 104),Z3879,Z5673⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z5942 u111 111),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z1740,(R Z7604 u119 119),Z1740,Z1740⟩,(R (R Z2904 u40 40) u64 64),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),Z6404,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2095 57),(R u126 Z3304 126),Z5236⟩,⟨⟨Z1078,Z6848,Z1078,Z1078⟩,(R Z2293 u76 76),Z3735,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨Z1377,(R (R Z7066 u74 74) u116 116),Z1377,Z1377⟩,Z2584,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R (R Z5707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z503 12),(R Z6024 u116 116),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1761,(R Z7729 u119 119),Z1761,Z1761⟩,(R u121 Z2962 121),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z800,(R Z6580 u101 101),Z800,Z800⟩,Z2173,Z3386,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z1121,(R (R Z6883 u116 116) u119 119),Z1121,Z1121⟩,(R u62 Z2354 62),Z3789,Z5589⟩,⟨⟨(R Z1495 u94 94),(R (R Z7154 u74 74) u99 99),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2632,Z4970,Z5740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u62 Z1510 62),(R (R (R Z7170 u74 74) u111 111) u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2663 u99 99) u116 116),Z4981⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6060,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z7769 u99 99),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z6664 u101 101) u111 111),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R (R Z2188 u74 74) u122 122),Z3439,(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z6888 u74 74),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2364 62),Z3823,Z5601⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5795 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1608,(R Z7288 u116 116),Z1608,Z1608⟩,(R (R u53 Z2741 53) u61 61),Z5018⟩,⟨⟨(R Z620 u5 5),Z6188,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1876,(R (R Z7817 u116 116) u119 119),Z1876,Z1876⟩,(R (R Z3093 u28 28) u64 64),(R (R Z5159 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z6741 u74 74) u99 99),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u12 Z2246 12),Z3591,Z5447⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z6928,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2454,Z3862,(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5846 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1658 u94 94),(R (R Z7472 u99 99) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z2815 126),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z663,(R Z6292 u119 119),Z663,Z663⟩,(R u104 (R u103 Z2061 103) 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z6783 u28 28),Z1023,Z1023⟩,Z2270,Z3674,Z5488⟩,⟨⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z7042 u74 74),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4908 u20 20) u84 84),(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5976,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1749,(R Z7648 u28 28),Z1749,Z1749⟩,(R u57 Z2940 57),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z720 7),Z6452,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2121 121),Z3319,Z5242⟩,⟨⟨Z1088,(R Z6855 u119 119),Z1088,Z1088⟩,Z2313,Z3758,Z5544⟩,⟨⟨Z1392,(R Z7078 u74 74),Z1392,Z1392⟩,Z2605,Z4928,(R (R Z5716 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5760 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1553,Z7193,Z1553,Z1553⟩,Z2668,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u12 Z550 12),(R Z6104 u74 74),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1822,(R Z7778 u99 99),Z1822,Z1822⟩,(R u57 Z3022 57),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6713 u74 74),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2212,Z3489,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z6892 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2377 126),Z3828,Z5609⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5801 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1630 u64 64),Z7303,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z644,(R Z6212 u101 101),Z644,Z644⟩,⟨(R Z1948 u40 40),(R (R (R Z7832 u99 99) u116 116) u119 119),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3104,(R (R Z5169 u20 20) u84 84)⟩,⟨⟨(R u90 Z907 90),Z6749,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u12 Z2252 12),Z3614,Z5455⟩,⟨⟨(R u57 Z1248 57),(R Z6939 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2480 u40 40) u64 64),Z3868,Z5657⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5855,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1695 65),Z7508,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u53 Z2826 53),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨Z682,Z6313,Z682,Z682⟩,(R u104 Z2068 104),(R u126 Z3201 126),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6791 u116 116),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2279,Z3708,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨Z1352,(R (R Z7046 u74 74) u99 99),Z1352,Z1352⟩,(R u121 Z2547 121),(R (R Z4912 u20 20) u84 84),Z5696⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5992 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1754,(R (R Z7671 u99 99) u116 116),Z1754,Z1754⟩,(R u121 Z2955 121),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z758,(R Z6484 u111 111),Z758,Z758⟩,(R u121 Z2128 121),Z3351,Z5251⟩,⟨⟨Z1105,(R Z6865 u99 99),Z1105,Z1105⟩,(R Z2320 u61 61),Z3762,(R (R Z5558 u63 63) u127 127)⟩,⟨⟨(R u90 Z1433 90),(R (R Z7133 u28 28) u74 74),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2611 u122 122),Z4952,Z5725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1578 u63 63),(R Z7248 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2674,Z5000⟩,⟨⟨(R u12 Z557 12),(R Z6128 u74 74),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1832,(R Z7792 u116 116),Z1832,Z1832⟩,(R u121 Z3047 121),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z6731 u74 74),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2237 u99 99) u111 111),Z3524,(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R Z6897 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2388 126),Z3833,Z5619⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5815 u63 63) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1639,(R Z7449 u28 28),Z1639,Z1639⟩,(R u62 Z2786 62),Z5036⟩,⟨⟨(R Z650 u69 69),Z6244,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u104 Z1963 104),(R (R Z3119 u116 116) u122 122),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z913 u84 84),Z6755,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2256,Z3619,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z6978,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u104 Z2497 104),Z3876,Z5665⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5867 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1724,Z7535,Z1724,Z1724⟩,(R (R Z2899 u40 40) u64 64),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z6348 u119 119),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z2083,(R u126 Z3301 126),Z5232⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z6837 u116 116),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R Z2290 u76 76),Z3716,Z5514⟩,⟨⟨Z1372,(R Z7060 u74 74),Z1372,Z1372⟩,Z2576,(R (R Z4916 u20 20) u84 84),(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z436 u74 74),(R Z6008 u101 101),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1758,(R Z7704 u119 119),Z1758,Z1758⟩,(R u121 Z2959 121),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z773,(R Z6532 u119 119),Z773,Z773⟩,Z2159,Z3382,Z5261⟩,⟨⟨Z1114,(R Z6879 u116 116),Z1114,Z1114⟩,(R (R Z2347 u101 101) u111 111),Z3780,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z1459,(R (R Z7144 u74 74) u119 119),Z1459,Z1459⟩,Z2623,(R (R Z4965 u63 63) u127 127),Z5732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5782 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z7270 u116 116),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z2683,Z5009⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z6168 u74 74) u119 119),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u104 Z1857 104),(R (R Z7801 u99 99) u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z3060 121),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6737 u74 74),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2241 u99 99) u111 111),Z3545,Z5434⟩,⟨⟨(R Z1205 u20 20),Z6902,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u126 Z2394 126),Z3858,(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5831 u63 63) u127 127),Z247,Z247⟩,⟨Z1651,(R Z7459 u116 116),Z1651,Z1651⟩,(R u62 Z2792 62),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z654,Z6260,Z654,Z654⟩,(R Z1975 u101 101),(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z958,(R Z6762 u116 116),Z958,Z958⟩,(R u12 Z2260 12),Z3647,Z5476⟩,⟨⟨(R u121 Z1279 121),Z7005,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2503 u111 111),Z3881,Z5678⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5956,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1741,(R (R Z7617 u99 99) u119 119),Z1741,Z1741⟩,(R u104 Z2920 104),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),Z6416,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2112 121),(R u126 Z3305 126),Z5237⟩,⟨⟨Z1079,(R Z6849 u99 99),Z1079,Z1079⟩,(R Z2294 u76 76),Z3737,Z5522⟩,⟨⟨Z1384,(R (R Z7072 u28 28) u74 74),Z1384,Z1384⟩,Z2585,Z4922,Z5709⟩⟩,⟨⟨⟨(R Z519 u3 3),(R Z6028 u119 119),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1762,(R (R Z7732 u116 116) u119 119),Z1762,Z1762⟩,(R u121 Z2963 121),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z6592 u111 111),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,(R Z2183 u122 122),Z3388,Z5269⟩,⟨⟨(R Z1124 u94 94),(R Z6884 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u62 Z2356 62),Z3801,Z5591⟩,⟨⟨(R Z1496 u94 94),(R (R (R Z7156 u74 74) u99 99) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2634,Z4972,(R (R Z5742 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5755,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u62 Z1515 62),Z7173,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R (R Z2664 u99 99) u116 116) u119 119),Z4982⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z6080 u101 101),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1818,Z7772,Z1818,Z1818⟩,Z3018,(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z6668 u101 101) u116 116),Z811,Z811⟩,Z2189,Z3446,Z5285⟩,⟨⟨(R u7 Z1135 7),(R Z6889 u74 74),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2365 62),Z3824,Z5602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5796,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1614,Z7298,Z1614,Z1614⟩,(R (R u53 Z2744 53) u61 61),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z631,Z6192,Z631,Z631⟩,⟨(R u53 Z1879 53),(R (R (R Z7821 u99 99) u101 101) u116 116),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5162 u20 20) u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z6744 u74 74),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2248,Z3609,Z5452⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z6933,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,(R (R Z2475 u40 40) u64 64),Z3863,(R (R Z5651 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5851 u63 63) u127 127),Z290,Z290⟩,⟨(R u1 Z1663 1),(R (R Z7477 u101 101) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2816 126),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z666,Z6304,Z666,Z666⟩,(R u104 (R u103 Z2062 103) 104),(R u126 Z3195 126),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u53 Z1032 53),Z6785,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2271,Z3675,(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z7043 u28 28) u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R u121 Z2535 121),(R (R Z4909 u20 20) u84 84),(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z387,Z5980,Z387,Z387⟩,⟨Z1750,(R (R Z7650 u28 28) u116 116),Z1750,Z1750⟩,(R u57 Z2945 57),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z6460,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2123 121),Z3322,Z5244⟩,⟨⟨Z1089,(R Z6856 u99 99),Z1089,Z1089⟩,(R Z2316 u61 61),Z3759,(R (R Z5550 u63 63) u127 127)⟩,⟨⟨Z1393,(R (R Z7080 u74 74) u116 116),Z1393,Z1393⟩,(R (R Z2607 u116 116) u122 122),Z4930,Z5718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1554,Z7198,Z1554,Z1554⟩,Z2669,Z4992⟩,⟨⟨(R u12 Z551 12),(R Z6112 u74 74),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1826,(R (R Z7780 u99 99) u116 116),Z1826,Z1826⟩,(R u57 Z3032 57),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z827 1),Z6714,(R u1 Z827 1),(R u1 Z827 1)⟩,Z2219,Z3498,Z5300⟩,⟨⟨(R u7 Z1145 7),(R Z6893 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2380 126),Z3829,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5804,Z141,Z141⟩,⟨(R (R Z1632 u28 28) u64 64),Z7373,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 (R u53 Z2780 53) 62),Z5029⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z6224 u111 111),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1949,(R (R Z7838 u101 101) u116 116),Z1949,Z1949⟩,Z3107,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 Z908 90),Z6751,(R u90 Z908 90),(R u90 Z908 90)⟩,Z2253,Z3615,Z5457⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z6942,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u104 Z2491 104),Z3873,Z5661⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5860,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z7510 u116 116),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R (R Z2850 u39 39) u63 63),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z693,(R Z6325 u101 101),Z693,Z693⟩,(R u104 Z2070 104),(R u126 Z3202 126),Z5222⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6810,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2280,Z3712,Z5509⟩,⟨⟨Z1358,(R Z7049 u74 74),Z1358,Z1358⟩,(R u121 Z2548 121),(R (R Z4913 u20 20) u84 84),(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5996,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,(R Z7683 u116 116),Z1755,Z1755⟩,(R u121 Z2956 121),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z762,(R Z6492 u119 119),Z762,Z762⟩,Z2131,Z3372,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1106,(R (R Z6867 u99 99) u116 116),Z1106,Z1106⟩,(R (R Z2342 u101 101) u111 111),Z3763,(R (R Z5565 u63 63) u127 127)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z7141 u74 74),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2612 u116 116) u122 122),Z4955,Z5726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1579 u63 63),(R Z7253 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2677,Z5004⟩,⟨⟨(R u12 Z559 12),(R (R Z6132 u28 28) u74 74),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1833,(R Z7793 u119 119),Z1833,Z1833⟩,(R u121 Z3048 121),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6732 u74 74),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2238 u111 111),Z3530,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨Z1182,(R (R Z6898 u74 74) u111 111),Z1182,Z1182⟩,(R u126 Z2390 126),Z3835,Z5622⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5816 u63 63) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1640,(R (R Z7451 u28 28) u116 116),Z1640,Z1640⟩,(R u62 Z2787 62),Z5040⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6248,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u104 Z1965 104),(R Z3120 u122 122),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6756,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u12 Z2257 12),Z3620,Z5473⟩,⟨⟨(R u121 Z1274 121),(R Z6980 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u104 Z2498 104),Z3877,Z5670⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5868 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1726,(R Z7538 u119 119),Z1726,Z1726⟩,(R Z2900 u64 64),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z6392 u111 111),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u57 Z2086 57),(R u126 Z3302 126),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z1076,(R Z6839 u28 28),Z1076,Z1076⟩,(R Z2291 u76 76),Z3719,Z5516⟩,⟨⟨Z1373,(R (R Z7061 u74 74) u99 99),Z1373,Z1373⟩,Z2581,(R (R Z4918 u20 20) u84 84),Z5705⟩⟩,⟨⟨⟨(R u12 Z453 12),Z6016,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1759,(R Z7719 u101 101),Z1759,Z1759⟩,(R u121 Z2960 121),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨Z774,(R Z6556 u28 28),Z774,Z774⟩,Z2162,Z3384,Z5262⟩,⟨⟨Z1115,(R Z6880 u119 119),Z1115,Z1115⟩,Z2348,Z3782,(R (R Z5586 u63 63) u127 127)⟩,⟨⟨Z1461,(R Z7148 u74 74),Z1461,Z1461⟩,Z2626,Z4966,Z5735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5787 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z7274 u99 99),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R u53 Z2731 53),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z599,Z6176,Z599,Z599⟩,⟨Z1859,(R (R Z7806 u101 101) u116 116),Z1859,Z1859⟩,(R Z3069 u127 127),(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z6738 u28 28) u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2242,Z3546,Z5436⟩,⟨⟨(R Z1207 u20 20),Z6923,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2396,Z3859,Z5632⟩⟩,⟨⟨⟨Z262,(R (R Z5836 u63 63) u127 127),Z262,Z262⟩,⟨Z1652,(R Z7461 u99 99),Z1652,Z1652⟩,(R u126 Z2809 126),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z655,(R Z6268 u99 99),Z655,Z655⟩,(R u104 (R u103 Z2057 103) 104),(R u126 (R u121 Z3157 121) 126),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6763 u119 119),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u12 Z2261 12),Z3649,Z5478⟩,⟨⟨(R u121 Z1280 121),Z7012,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2507,(R (R Z4904 u20 20) u84 84),(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5960 u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1743,(R Z7628 u116 116),Z1743,Z1743⟩,(R u104 Z2924 104),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z6428 u101 101),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2115 121),(R u126 Z3306 126),Z5238⟩,⟨⟨Z1081,Z6852,Z1081,Z1081⟩,Z2295,Z3739,Z5525⟩,⟨⟨Z1388,(R Z7073 u74 74),Z1388,Z1388⟩,Z2586,Z4923,Z5710⟩⟩,⟨⟨⟨Z535,(R Z6032 u74 74),Z535,Z535⟩,⟨Z1764,(R (R Z7734 u28 28) u99 99),Z1764,Z1764⟩,(R (R u121 Z2964 121) u122 122),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z6600 u119 119),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,(R (R Z2185 u74 74) u122 122),Z3390,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z6885 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u62 Z2358 62),Z3803,(R (R Z5597 u63 63) u127 127)⟩,⟨⟨(R Z1498 u94 94),(R (R (R Z7157 u74 74) u99 99) u119 119),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R (R Z2660 u99 99) u116 116) u119 119),Z4973,(R (R Z5746 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19247 ok19247)
