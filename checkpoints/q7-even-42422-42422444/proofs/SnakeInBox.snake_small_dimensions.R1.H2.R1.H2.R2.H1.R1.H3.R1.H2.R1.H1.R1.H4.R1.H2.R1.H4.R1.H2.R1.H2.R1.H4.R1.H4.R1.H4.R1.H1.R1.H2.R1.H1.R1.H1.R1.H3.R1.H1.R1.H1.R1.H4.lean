import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 972874282441244704) (lf 90117)) (node (lf 53328528777241) (lf 136348770959466) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 918828887084433452) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906414757) (lf 747672307484590088) (lf 15906414757) (lf 15906414757))) (node (node (lf 1138699) (lf 3473779) (lf 8781623053369664536624) (lf 1138699)) (node (lf 97318390292645) (lf 7896161310237346398232) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 8486466143189543338036) (lf 16040730831) (lf 16040730831)) (node (lf 7584194637) (lf 8781325796003048243212) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 9150449837458353291292) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 1080980466318344264) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859763) (lf 8781325800401094754324) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 102263910383674) (lf 2214797335) (lf 2214797335)) (node (lf 11732696719070832476190) (lf 1032264) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967087307) (lf 1008923972731666518) (lf 14967087307) (lf 14967087307)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3260753) (lf 1071965570347876384) (lf 1138823)) (node (lf 12013838499) (lf 10201137176) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 1035922480751755308) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 7305703361494888349704) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479126669) (lf 3506557) (lf 8191291225207982391364) (lf 112710479126669)) (node (lf 7449485359) (lf 105563585773596) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 102261695512634) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438291503) (lf 882782497342226444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 116559775957036) (lf 16577454247) (lf 16577454247)) (node (lf 118211661586583) (lf 136347495776328) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 765693303332274196) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122707067016) (lf 105562176995392) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953567408) (lf 14362165334) (lf 12953567408) (lf 12953567408)) (node (lf 15101305045) (lf 1080990361923174502) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 7969876227838769135638) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 7527136372163099492404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 135805189808295) (lf 8191291192222633558024) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 810731505138958360) (lf 8560262136579375169606) (lf 647215)) (node (lf 16040583343) (lf 7895981168451274506268) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1116998268757803072) (lf 5839151123) (lf 5839151123)) (node (lf 62129722695761) (lf 7969759128750899150860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136316053) (lf 837764098019508268) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405189058732654616) (lf 12080463924) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332287348761) (lf 1035940071595622476) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007725) (lf 7674638249566820237332) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236565) (lf 9329164360) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 14967038159) (lf 936830094608564244) (lf 14967038159) (lf 14967038159)) (node (lf 3309867) (lf 8781623039076013375510) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3441003) (lf 8781587021274110623786) (lf 581639)) (node (lf 102816082665643) (lf 8855301930079440338968) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 7822338320538517733428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016103) (lf 7231790286609372577804) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 10470121500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607889) (lf 9150395794262824747036) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 8855401031261475225664) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 7674755338759085572108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777031044749778950) (lf 98965375500340) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4362575931) (lf 116561118134336) (lf 4362575931) (lf 4362575931)) (node (lf 136903762043093) (lf 8855446078252865290324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 8781695095570539806740) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 1008923973604081750) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 837764093523214380) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958062288) (lf 5682263782215928414216) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359035) (lf 7453376403172240179226) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 936853181466918944) (lf 155659)) (node (lf 53330676293657) (lf 136348502573176) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 129757540286628) (lf 936823494652723208) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 614411) (lf 3408249) (lf 7969885257028256448574) (lf 614411)) (node (lf 97318390243469) (lf 8265105198911463276568) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 9150593965840568942644) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 6272586616372495335436) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 12080734260) (lf 1543675923) (lf 1543675923)) (node (lf 4094074917) (lf 9150503880653881835548) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 117654858416200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958549) (lf 6272586620770541846548) (lf 958549) (lf 958549))) (node (node (lf 5972893719) (lf 102263910547514) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 13691076684) (lf 12819325103) (lf 12819325103)) (node (lf 14967005339) (lf 1080981565830152278) (lf 14967005339) (lf 14967005339)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1044949469739221024) (lf 1204363)) (node (lf 15235080355) (lf 123155503644696) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9150666019036560490540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 7674728314962298044424) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 8560262135479863541828) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 117658213859356) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 9150503897146556252218) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 972854491231813644) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801155093) (lf 1138794) (lf 46732801155093) (lf 46732801155093)) (node (lf 135252682358950) (lf 11543593004) (lf 135252682358950) (lf 135252682358950)) (node (lf 8191327264458147414166) (lf 136347898544200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147497) (lf 909808493555613716) (lf 8121147497) (lf 8121147497))) (node (node (lf 118757524684936) (lf 117656804573256) (lf 118757524684936) (lf 118757524684936)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 1117019159881777254) (lf 14832803997) (lf 14832803997)) (node (lf 3293473) (lf 7969885235038023893014) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 8191291208715307974694) (lf 11074084997)) (node (lf 1324114368627269638) (lf 7527082313574408159256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724082885) (lf 864790091615698996) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076843046387410583718) (lf 8560262102494514708488) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 83572212432920) (lf 8781695123058330501190) (lf 1302673)) (node (lf 62126769446957) (lf 8855211860285916020764) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 918839884214009920) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 7305703363693911605260) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136283269) (lf 963864887586111532) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 105565599039546) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 1080976068272013388) (lf 53332287332425) (lf 53332287332425)) (node (lf 1933532) (lf 8191237155624174780436) (lf 1933532) (lf 1933532))) (node (node (lf 10478020865789331144716) (lf 112159515197516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1044931878425788464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 855768595756744730) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3260783) (lf 7674701315354766327856) (lf 1630343)) (node (lf 837765199746654346) (lf 954846689523990552) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 918833287144243252) (lf 5436465223) (lf 5436465223)) (node (lf 59930564976683) (lf 7969660049559096819724) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473613) (lf 837755301926486044) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 8486340029205837201436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330671253) (lf 1080969471202246720) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 8781587004781436207116) (lf 974947) (lf 974947))) (node (node (lf 10671562903) (lf 1116991672963498036) (lf 10671562903) (lf 10671562903)) (node (lf 4362575925) (lf 12885770304) (lf 4362575925) (lf 4362575925)) (node (lf 136903762043033) (lf 9150621005030519259220) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260681) (lf 747680004065984534) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1117010364661170262) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 837764095804915756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 8781316786604770230280) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 8781587012478017601562) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 891820483057057824) (lf 548883)) (node (lf 87046201075363972785569808) (lf 702645109585575960) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933703852101) (lf 918828890439909420) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 7305658325498614562824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 3506553) (lf 8781623061066245931070) (lf 1663115)) (node (lf 1062946280693907620) (lf 8855446045267516456984) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 98964503085108) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 7453178237092054122508) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 12885426187) (lf 10403094675) (lf 10403094675)) (node (lf 12148162724) (lf 1035913684658733084) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881991) (lf 123152416637000) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 7305604288900155785236) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797321) (lf 963875882702389312) (lf 2214797321) (lf 2214797321)) (node (lf 4362592317) (lf 123159530176596) (lf 4362592317) (lf 4362592317)) (node (lf 122060556353690) (lf 1080981566769725526) (lf 122060556353690) (lf 122060556353690)) (node (lf 3195163) (lf 8781442895090918227990) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1071975465952673824) (lf 1597587)) (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 7527109350565335220276) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 7674737322161552801800) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980775231620) (lf 9060286475) (lf 8191264204709729747014) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1116994970625966138) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317645164718) (lf 7969732107153134878732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626131) (lf 16107266160) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989973884518550) (lf 102266661453876) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798001593970114710) (lf 8855392030659290234956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708339416) (lf 1071938082556870676) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10404224882845061103626) (lf 126452897726536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 6644359235) (lf 15033417824) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001951) (lf 1117024657439916144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 8560199059796312801302) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 7010555475006696325162) (lf 13221601413)) (node (lf 15503581351) (lf 9150395792063801491480) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 918833285130944564) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642343) (lf 5534689831825006821388) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433739) (lf 1008889888475185176) (lf 8781623067663315697738) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 7084360458003596869660) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 8781442889593360089100) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230218758660702340) (lf 94567329153068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178115550791936065562) (lf 123157785346106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48933972287513) (lf 1117004866230616140) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544902398014) (lf 8191246162823429537812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86321998758028) (lf 1008922874092453972) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295802051) (lf 7896017206044386557996) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315920) (lf 5534653800828964536328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326257) (lf 936833390257373210) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3375473) (lf 7674728336952530599984) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 83569997840408) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7896161325630509187124) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261609002) (lf 675616912067182604) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 864776895194464284) (lf 3959857203) (lf 3959857203)) (node (lf 990909030104334484) (lf 954875276826345544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 811091) (lf 8781695091172493295628) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 102263910105146) (lf 14429642899) (lf 14429642899)) (node (lf 4094074909) (lf 13690830920) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930329) (lf 116556689129556) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195149) (lf 936831191234117654) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 1117015861950873696) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 864785691287486508) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 7231799291609604079624) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 972868784883023904) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1071964470836232224) (lf 1138821)) (node (lf 3422855203) (lf 94568200896536) (lf 3422855203) (lf 3422855203)) (node (lf 48933166948361) (lf 954857687458938924) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 7969759126551875895304) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 8560181070686570725444) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1116976278928293912) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 864793390150582330) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 747674506507845644) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 102266124582956) (lf 12819259559) (lf 12819259559)) (node (lf 119311441649815) (lf 126450951569480) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 8559982885914686996500) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 1035933476472012864) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575905) (lf 136353669906516) (lf 4362575905) (lf 4362575905)) (node (lf 1843421) (lf 1117015860944126048) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 8781505945485701529622) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490135) (lf 8560262117887677497380) (lf 872488965)) (node (lf 12148121765) (lf 774702703623634968) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 8855274923874838855732) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 7674755336560062316552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 10201653272) (lf 8191291226307494019142) (lf 385035)) (node (lf 12819226795) (lf 7084324429206577840156) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 1008911876090298432) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 7010528436916257636364) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 1106046) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705049) (lf 116560312827956) (lf 8120705049) (lf 8120705049)) (node (lf 66526426882133) (lf 8855401037858544992332) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712007896) (lf 8781415872393642328084) (lf 16712007896) (lf 16712007896))) (node (node (lf 12550660251) (lf 131950724382792) (lf 12550660251) (lf 12550660251)) (node (lf 15235326147) (lf 15436071014) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424395685918) (lf 792710508083281932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 8560226081394077073430) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7674737340853250474026) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 7527136356769936703512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 1035926877187407924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621357445551800392) (lf 6124985642184786214924) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1695879) (lf 1080947482513244184) (lf 8560289163674697580624) (lf 1695879)) (node (lf 132504104607919) (lf 8264952078723155656732) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308434414017740820) (lf 9150539929242110165056) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057660081) (lf 8781532961585907662860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 98965106786356) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466155454618) (lf 136351925076026) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769369) (lf 8855401042256591503444) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 8781587009179482718228) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 14295801989) (lf 8855247897879028072492) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 7231754255613330292744) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178809) (lf 7453232287984164061210) (lf 3178809) (lf 3178809)))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 8781541988576371720240) (lf 684626317392527492)) (node (lf 26941055082509) (lf 8265060162915189489688) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8855392017465150701620) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 7453160222693544607756) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 1035913685531148316) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 963886874261880904) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 7305586274501646270484) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 963872583899070522) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956063) (lf 15435874376) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117012018962530456) (lf 8486511197877514797142) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3162383) (lf 6272640665065582018582) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 126452897923174) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 864785693569187884) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15235326117) (lf 8191029983444245594120) (lf 15235326117) (lf 15235326117)) (node (lf 3178821) (lf 855780690384781344) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 1071953475719790624) (lf 155653)) (node (lf 53328528777233) (lf 9329164394) (lf 53328528777233) (lf 53328528777233)) (node (lf 40136939708425) (lf 94565114118188) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757943185604) (lf 792708304429383688) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 106507) (lf 3506547) (lf 8781695110963702595632) (lf 106507)) (node (lf 130304007577771) (lf 8265096191712208519192) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8855401024664405458996) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 693631310576697356) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 85771236130844) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 864776898818342940) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1117009263874179144) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 693635708623208468) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 1116994971229945914) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575611) (lf 116561923440716) (lf 12953575611) (lf 12953575611)) (node (lf 14967087259) (lf 8855473100950141190230) (lf 14967087259) (lf 14967087259)) (node (lf 3326223) (lf 8781415873493153955862) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3293521) (lf 1044946171204288544) (lf 1204359)) (node (lf 15235063971) (lf 112160387203096) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 1080958476085968940) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 7674638242969750470664) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293049477) (lf 3539325) (lf 8560226106682844512324) (lf 95118293049477)) (node (lf 3154468903) (lf 10469572636) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 1080966172667084858) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110620845065368920025317422) (lf 891789696731185164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 15033524320) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 117659287601196) (lf 16577454231) (lf 16577454231)) (node (lf 135804653068487) (lf 8456585288) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023655) (lf 855765297221861396) (lf 2023655) (lf 2023655))) (node (node (lf 972861642219094152) (lf 105562445430848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581246) (lf 131955757547606) (lf 1581246) (lf 1581246)) (node (lf 15101305037) (lf 1117019159479009382) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8781532967083465801750) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8191246172719034187814) (lf 4630618117)) (node (lf 1324083581831888902) (lf 9150359763266782461976) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12249124497688531386380) (lf 7822284277342989189172) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9076870068535266394310) (lf 8560226073697495678984) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590002182) (lf 837753102634795032) (lf 8781623065464292442182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 8264916049926136627228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 105561572573248) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 8781415867995595816972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626117) (lf 864785695783780396) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 8855473095452583051340) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 8560081965106489327636) (lf 892989) (lf 892989))) (node (node (lf 18143888236557) (lf 1008918476045942860) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 16107159664) (lf 15235375299) (lf 15235375299)) (node (lf 14967038111) (lf 891809491497566256) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 738675003700281370) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3457387) (lf 8560262121186212380714) (lf 1122439)) (node (lf 102815948431523) (lf 9150449835259330035736) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 7896125296833490157620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803303) (lf 7305577262904345001996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 774704907143184412) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 810733703289798684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 9150548936441364922432) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367650955440) (lf 7969930265536739541004) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777031044682629126) (lf 1080962875676033076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124085) (lf 117660629778496) (lf 4094124085) (lf 4094124085)) (node (lf 119311441764505) (lf 9150593983432754987092) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178761) (lf 6125012669280108625942) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1035945571368353878) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7527109346167288709164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709823844560) (lf 666607513789169672) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391803) (lf 7674737332057157451802) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 972881979022753824) (lf 286731)) (node (lf 87045020344130017658339344) (lf 136348771008632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 918828889097732140) (lf 57730333745223) (lf 57730333745223)) (node (lf 129757942939812) (lf 972852292208558088) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1155211) (lf 3424633) (lf 7969930293024530235454) (lf 1155211)) (node (lf 130304007577765) (lf 8486466127796380549144) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 9150620987438333214772) (lf 16040714439) (lf 16040714439)) (node (lf 16175177901) (lf 7010456379322219577356) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 12483387450) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 9150539909450900865052) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 1080981565829988424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958517) (lf 6493947549655459119124) (lf 958517) (lf 958517))) (node (node (lf 2214797333) (lf 105562176553024) (lf 2214797333) (lf 2214797333)) (node (lf 12819325087) (lf 131955086458956) (lf 12819325087) (lf 12819325087)) (node (lf 14966939803) (lf 1117010363385987158) (lf 14966939803) (lf 14966939803)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1071971067906097184) (lf 1335435)) (node (lf 12013887651) (lf 126454038577176) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094859710474) (lf 1080958477025542188) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407277777095) (lf 7969876220142187741192) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 8781623064364780814404) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 954865384040333370) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 999876089398689804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 16107044871) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682358934) (lf 131952938975276) (lf 135252682358934) (lf 135252682358934)) (node (lf 9076798002144061571222) (lf 8265096220299510841420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121032793) (lf 936830091722489876) (lf 8121032793) (lf 8121032793))) (node (node (lf 118757524668552) (lf 117657073008712) (lf 118757524668552) (lf 118757524668552)) (node (lf 4765294659) (lf 15033253984) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 1117024657037197418) (lf 14832738461) (lf 14832738461)) (node (lf 3326241) (lf 8191246163922941165590) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 8781587019075087368230) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 7822230218754297856024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 8855301945472603127860) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 8781623031379431981064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433745) (lf 954846692946640920) (lf 8191291228506517274698) (lf 1433745)) (node (lf 62125695672337) (lf 9150359765465805717532) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761491) (lf 8855355995265201438784) (lf 1761491) (lf 1761491)) (node (lf 13577312605488242360368) (lf 7674638245168773726220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6641530511650192507012) (lf 1008900883859898412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 12482838586) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 1117004865827848268) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 8781532965983954173972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10478020867438799912972) (lf 963886877550231636) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953832472922519257092) (lf 810742495758942252) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018337) (lf 1044931878828441648) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 882790193923620890) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3285391) (lf 7969849220534656024624) (lf 1122313)) (node (lf 837764100167843978) (lf 963853888912949272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376005711) (lf 8855355988668131672116) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 864776899690758172) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564880016) (lf 837755299711893532) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990910679573217476) (lf 1116998268758081600) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974931) (lf 8191327223218675843084) (lf 974931) (lf 974931))) (node (node (lf 118208171548823) (lf 98965107228724) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 1035944470984310868) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 792716001010778134) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 117656804900950) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 8855274919476792344620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 5682272789415183171592) (lf 1859779) (lf 1859779)) (node (lf 3162431) (lf 1071946878649925664) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 936856480001851424) (lf 548899)) (node (lf 1335331) (lf 7526974227183351070744) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 954857686116761644) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 7674593206973476683784) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3187075) (lf 7674737355146901635140) (lf 1155085)) (node (lf 1062946280693907596) (lf 9150593950447406153752) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 9150666023434607001652) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7674539165976971395084) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 12886040640) (lf 12013707411) (lf 12013707411)) (node (lf 12148162708) (lf 1116978477548781596) (lf 12148162708) (lf 12148162708)) (node (lf 135804653084887) (lf 1080987063388209224) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 7453178241490100633620) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233353) (lf 1008911876090232839) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592305) (lf 126458065109076) (lf 4362592305) (lf 4362592305)) (node (lf 122060556288154) (lf 1117010363788755030) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244315) (lf 7231979443291280621590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3359063) (lf 7969759141945038684196) (lf 1597603)) (node (lf 1315075282931302404) (lf 10201579544) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 13893198019) (lf 8264979113515059462196) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 7969885227341442498568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 702645106632753159) (lf 8560199086184591867974) (lf 253969)) (node (lf 12819243183) (lf 10470015004) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670284) (lf 918839882200711232) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131957436039342) (lf 7231871351402665394188) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525670547) (lf 16644104312) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362510361) (lf 105565196386356) (lf 4362510361) (lf 4362510361)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 16712122600) (lf 8781388850795878055956) (lf 16712122600) (lf 16712122600))) (node (node (lf 10671595675) (lf 126453166161992) (lf 10671595675) (lf 10671595675)) (node (lf 13356277955) (lf 15435907174) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 792708309462679560) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 8781559988681230073878) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 7305703380186586021930) (lf 11074183301)) (node (lf 1035923583015338118) (lf 810731504266543128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 954862082686779444) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243913) (lf 5682263784414951669772) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695883) (lf 1008889885857349643) (lf 8191327260602071187536) (lf 1695883)) (node (lf 11216124835161333678096) (lf 810733699665920028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728659) (lf 8265096213702441074752) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 7305793435686459179020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957683957892) (lf 837768496066019380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 126456320278586) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865689) (lf 8265105231896812109908) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544365527102) (lf 8781541973183208931348) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120956816408724) (lf 116557561544788) (lf 120956816408724) (lf 120956816408724)) (node (lf 14295867589) (lf 8264952087519248678956) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401457315872) (lf 5682227753418909384712) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 972862187813208090) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143286557491204) (lf 3408241) (lf 7969876242132420296752) (lf 9740205143286557491204)) (node (lf 33538393350187) (lf 1080947480969412632) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731147) (lf 8265096207105371308084) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176133265261412394) (lf 6493929530858903093260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288604689) (lf 963856091224653852) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 7527136358968959959068) (lf 1482931) (lf 1482931)) (node (lf 990910679573102740) (lf 112157300195400) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 811059) (lf 675621310113693716) (lf 811059) (lf 811059))) (node (node (lf 14429708439) (lf 918836587893719098) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 14227767368) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570708) (lf 9150666041026793046100) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 972859988789952534) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 1117015862219309152) (lf 14966579355) (lf 14966579355)) (node (lf 963883583311200390) (lf 7822284272944942678060) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906709731) (lf 7305586267904576503816) (lf 15906709731) (lf 15906709731)) (node (lf 3350935) (lf 792726996127137824) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 936857579513495584) (lf 1204357)) (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 963864885371519020) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808136231) (lf 8560054936911655288840) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 8781541999571487998020) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 94568469331996) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 8855301948771138011194) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 765688905285763084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 14228217940) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 105564659515436) (lf 12819259543) (lf 12819259543)) (node (lf 135804250415255) (lf 1080990361923141704) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 8781343814799604269076) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280507029) (lf 105562445267008) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362477601) (lf 14228111444) (lf 4362477601) (lf 4362477601)) (node (lf 1810645) (lf 123153758896224) (lf 1810645) (lf 1810645)) (node (lf 3440925) (lf 7305793441184017317910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 7305793449980110340134) (lf 1409359877)) (node (lf 11611185285) (lf 7822194189957278826520) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 9150422829054728552500) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 7969903241739952013320) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 10200743947) (lf 8560226107782356140102) (lf 385031)) (node (lf 16040452267) (lf 774704902646890524) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 1035933474257174592) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856913489) (lf 7231889365801174908940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525703317) (lf 1032203) (lf 117108525703317) (lf 117108525703317)) (node (lf 171528109326360) (lf 117659824472116) (lf 171528109326360) (lf 171528109326360)) (node (lf 48934106603545) (lf 963882478899740748) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040507) (lf 7010555462912068419604) (lf 1040507) (lf 1040507))) (node (node (lf 12550627475) (lf 136348502523976) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 16107044970) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357382309134366) (lf 972854493178429452) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326247) (lf 8781587010278994346006) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 3342697) (lf 7969885246033140170794) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7822284261949826400280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 1080962874132201524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860044872) (lf 6272559594774731063308) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1433759) (lf 1116976279532273688) (lf 8781650092559614853200) (lf 1433759)) (node (lf 106114751766673) (lf 8486313007608072929308) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 954868682575216704) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132506789224625) (lf 7674737324360576057356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256524826167014998022) (lf 954862086109429812) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104466155389082) (lf 12483280954) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426767385) (lf 9150548947436481200212) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 8191327227616722354196) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 116557293273172) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 9150395803058917769260) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709890961617) (lf 7453115184498247565320) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227961) (lf 7674593216869081333786) (lf 3227961) (lf 3227961)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 7969930285327948841008) (lf 79174032212100)) (node (lf 90673421238059478307651620) (lf 918817893981454360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448523) (lf 9150539922645040398388) (lf 14027448523) (lf 14027448523)) (node (lf 7584194667) (lf 7674521151578461880332) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456909) (lf 85771235967004) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 8486367050803601473564) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 1008922871206674504) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 7674521155976508391444) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 963872584167505978) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893935505438) (lf 868424) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454570648) (lf 1008923971389489238) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211535) (lf 7453232285785140805654) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 126453166358630) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466157489704943750) (lf 8855301941074556616748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906709701) (lf 8781325793804024987656) (lf 15906709701) (lf 15906709701)) (node (lf 3227973) (lf 882802288551657504) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 882809985133166624) (lf 286725)) (node (lf 53330676293661) (lf 1117024658312331376) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 1080958476085690412) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757943185572) (lf 882780298318970888) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 221195) (lf 3252619) (lf 7305793463174249873470) (lf 221195)) (node (lf 95119232770189) (lf 954846691000483864) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 963869284760207412) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 6051225687487578062860) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248239752) (lf 11543863340) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 85769021095964) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 116556688949320) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255098540210) (lf 6051225691885624573972) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1677910025) (lf 1116994971498381370) (lf 1677910025) (lf 1677910025)) (node (lf 12953575599) (lf 117661435084876) (lf 12953575599) (lf 12953575599)) (node (lf 14832722075) (lf 9150621006130030886998) (lf 14832722075) (lf 14832722075)) (node (lf 3162391) (lf 7010555464011580047382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3342673) (lf 972891874627551264) (lf 1335431)) (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1116987273641803820) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 7305793433487435923464) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112710479093893) (lf 3359103) (lf 8781587035567761784900) (lf 112710479093893)) (node (lf 4228243499) (lf 112160655638556) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 918836585679126586) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110621361578709332299202606) (lf 909804095509102604) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577257623) (lf 123156845821996) (lf 16577257623) (lf 16577257623)) (node (lf 122609976533143) (lf 1117024657037197384) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 882786895388737556) (lf 2023639) (lf 2023639))) (node (node (lf 118757524684948) (lf 112155286896647) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953567408) (lf 136353804124246) (lf 12953567408) (lf 12953567408)) (node (lf 15101304989) (lf 9150666050922397696102) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 7453376400973216923670) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 7969903258232626429990) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 7084360455804573614104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 8265006135112823734324) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9076870068535266394278) (lf 8781587002582412951560) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187979) (lf 864774700667502616) (lf 8560289158177139441734) (lf 1187979)) (node (lf 1450033) (lf 8486276978811053899804) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 7896125303430559924288) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 7010555458514021908492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108525670533) (lf 94567328710700) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064422427) (lf 136351522422836) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106505241) (lf 9150621000632472748108) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711434936395595836) (lf 8781442893991406600212) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 15944730714125) (lf 112159515033676) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 16644030584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926440472734) (lf 936845487368699952) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 747682203089240090) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3162479) (lf 8781623050071129653290) (lf 1237127)) (node (lf 6862972516324592599178) (lf 864774699795087384) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 8265060178308352278580) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 7453151215494289850380) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140957193) (lf 810733703893778460) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880044) (lf 7084387479601361141788) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510599237781) (lf 963875881829974080) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085497268139327664) (lf 8191291194421656813580) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893331) (lf 1080962875944468532) (lf 10268893331) (lf 10268893331)) (node (lf 4094124077) (lf 123158187999296) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 1008922873220038740) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211529) (lf 7674539171474529533974) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 117657073172566) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 8264979109117012951084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8781541976481743814682) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 1044939574134423584) (lf 548875)) (node (lf 87046200935750735069642768) (lf 85772107743256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 8855355984270085161004) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1071931485487104008) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3449251) (lf 8781587032269226901566) (lf 1269899)) (node (lf 130304007577741) (lf 963853890255241240) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1035926878798266420) (lf 16040845519) (lf 16040845519)) (node (lf 1941709) (lf 7231817308207136849932) (lf 1941709) (lf 1941709))) (node (node (lf 3422740499) (lf 12885426183) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025196665124454420) (lf 954848891365916700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1117010363385823304) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 7010456383720266088468) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 954868683447631936) (lf 1677893641) (lf 1677893641)) (node (lf 864796144299262110) (lf 136353133035596) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14161633435) (lf 117656200757334) (lf 14161633435) (lf 14161633435)) (node (lf 3293463) (lf 7969786155846221561878) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3473749) (lf 999917870841004064) (lf 1597579)) (node (lf 15235113123) (lf 10201415704) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 7084387492795500675124) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407277777063) (lf 8191237149027105013768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 8781695121958818873412) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 126454307012636) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 102263037968442) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436235982) (lf 1044912086343483404) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516071190675) (lf 16107233392) (lf 99516071190675) (lf 99516071190675)) (node (lf 135251876954262) (lf 136350985551916) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076770979996205891734) (lf 8486457149184428113996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 972858889278324756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 123151745351691) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 131956428636256) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 131949851967594) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 8781541974282720559126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 8191327237512327004198) (lf 10000375941)) (node (lf 11745419427) (lf 7896017195049270280216) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082829) (lf 9150449850652492824628) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 8560289124092278980616) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 963853892201398296) (lf 8560226109981379395658) (lf 1695889)) (node (lf 11215908654132681342992) (lf 774704906270769180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 9150503900445091135552) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 7969786150348663422988) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7822122132367603810436) (lf 94567328989228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665770) (lf 112162668904506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332377) (lf 112158642618444) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529118) (lf 7674737328758622568468) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86322065875085) (lf 963886877818667092) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 7527082324569524437036) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 1044949471014486096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 891797393312579610) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 8781505959779352690736) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 1008889885857742872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 9150503893848021368884) (lf 7449747535) (lf 7449747535)) (node (lf 58830516477995) (lf 8559955859918876213260) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 85771235688476) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564863632) (lf 8855274910680699322396) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990910679573217428) (lf 105561572851776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974899) (lf 8560262104693537964044) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 98965375664180) (lf 14429659287) (lf 14429659287)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493337) (lf 1080980466318524500) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 882787994900365334) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1035951068926492768) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 9150422824656682041388) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 675614713043927048) (lf 1859747) (lf 1859747)) (node (lf 3244351) (lf 882796790993436704) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 972885277557686304) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8855139800492854706200) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 8855392013067104190508) (lf 44535120437257) (lf 44535120437257)) (node (lf 65427989127239) (lf 7969741112153366380552) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 42334217805837) (lf 3219847) (lf 7969885260326791331908) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 1035911485635477528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1080962875072053300) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929895) (lf 7969687071156861091852) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 1105992) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 9150666010240467468316) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881943) (lf 1117015860944044104) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 7674539170375017906196) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1008911876090232843) (lf 5972959257) (lf 5972959257)) (node (lf 4362592289) (lf 14227947604) (lf 4362592289) (lf 4362592289)) (node (lf 120960373571738) (lf 1035951068054077536) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277083) (lf 7674701301061115166742) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7969786163542802956324) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 6641602569237720039448) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 8486340042399976734772) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 702645113813434392) (lf 8781560015069509140550) (lf 385041)) (node (lf 16040468655) (lf 6641602571436743295004) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 954868679756546112) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1080995317645164718) (lf 7674593209172499939340) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283283) (lf 16644137080) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 12080185396) (lf 8120705077) (lf 8120705077)) (node (lf 53332287348821) (lf 954875279644983372) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712122584) (lf 6494019607249497178132) (lf 16712122584) (lf 16712122584))) (node (node (lf 10537361555) (lf 9329000520) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 131956831289446) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 666609718516678668) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227943) (lf 7969930271034297679894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 7969786166841337839658) (lf 13221666949)) (node (lf 1400875) (lf 837753098406936600) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 963869282075738164) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755017) (lf 666609712812425228) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302663) (lf 1008889888743620632) (lf 8560262142076933308496) (lf 1302663)) (node (lf 106114751783085) (lf 7527082315773431414812) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486623812) (lf 8486457142587358347328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507191877809) (lf 7674728317161321299980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309060) (lf 864790093561856052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911211163) (lf 12483117114) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 8486466160781729382484) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408716) (lf 1080980468130512980) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289221) (lf 8486313016404165951532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457250336) (lf 630578716770140168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 1071941381091754010) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3441009) (lf 7674737344151785357360) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 1116976278525247512) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8486457135990288580660) (lf 6375989319) (lf 6375989319)) (node (lf 109412288167125515646877738) (lf 7231799293808627335180) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 1008892087766876188) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 7822284264148849655836) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1080976068271767624) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 6493929535256949604372) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 954865384644313146) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 14362001480) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638552) (lf 1080980467258097748) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293453) (lf 1044917583901622294) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1080990363735162982) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 8265006130714777223212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638225093) (lf 7674521149379438624776) (lf 15638225093) (lf 15638225093)) (node (lf 3408193) (lf 909820588183601184) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 972886377069330464) (lf 1335429)) (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 8855401020266358947884) (lf 57730333810761) (lf 57730333810761)) (node (lf 65427854647335) (lf 8781415865796572561416) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95117487743109) (lf 3441021) (lf 7969903274725300846660) (lf 95117487743109)) (node (lf 3288719399) (lf 98966515908636) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 9150449853951027707962) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324327) (lf 792710503452639244) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 11543314476) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631495) (lf 126452293746760) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 738671705165398036) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307280507017) (lf 1116998269764829248) (lf 119307280507017) (lf 119307280507017)) (node (lf 11806208975238779502624) (lf 123159664394326) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1810637) (lf 9150666047623862812768) (lf 1810637) (lf 1810637)) (node (lf 3490077) (lf 7453367393773962166294) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 7674728331454972461094) (lf 2483101701)) (node (lf 12148056197) (lf 8264916047727113371672) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 837768495193604148) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 8560199052099731406856) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 10201686040) (lf 8781587036667273412678) (lf 385055)) (node (lf 12819226791) (lf 7527046286976412385308) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 105560230395968) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 7453250294686092181516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190661) (lf 1138814) (lf 99516071190661) (lf 99516071190661)) (node (lf 1405189058732654616) (lf 123157382692916) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332287348809) (lf 1008918473831350348) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007723) (lf 7231916391796985692180) (lf 1007723) (lf 1007723))) (node (node (lf 6862900449933387776138) (lf 136348770959432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 16643981418) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 972854493581082636) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 8191327228716233981974) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3359083) (lf 8560181056392919564330) (lf 188423)) (node (lf 90068884532267569981440010) (lf 7896071238244798824472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 1116991671688036404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621361844068098120) (lf 6493920523659648335884) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1695903) (lf 1116976279800709144) (lf 8781695128555888640080) (lf 1695903)) (node (lf 132504104607917) (lf 810733701947621404) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 8486466149786613104704) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919587536) (lf 7969885229540465754124) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84023517438318590189256710) (lf 963869285364187188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816283967642) (lf 12885491776) (lf 102816283967642) (lf 102816283967642)) (node (lf 103972048137830297584074776) (lf 963886876946251860) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 810742499382820908) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 7674476113383164837896) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277113) (lf 7305676349792728727578) (lf 3277113) (lf 3277113)))) (node (node (node (lf 83572078723204) (lf 3359091) (lf 8781587024572645507120) (lf 83572078723204)) (node (lf 90673421238057828838834188) (lf 8855355973274968883224) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448519) (lf 954862085505450036) (lf 14027448519) (lf 14027448519)) (node (lf 7315742797) (lf 7969669056758351577100) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940557) (lf 1080949681804935196) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 864776897476165660) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 1035944469373550664) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 8191029990041315360788) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 1008908580441292858) (lf 1677910037) (lf 1677910037)) (node (lf 11732696719620923932702) (lf 16107044936) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1117015867454554264) (lf 8855446079352376918102) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244303) (lf 7674593214670058078230) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793629) (lf 131950724382826) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120453701) (lf 9150449846254446313516) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709669) (lf 693629111553441800) (lf 15906709669) (lf 15906709669)) (node (lf 3162439) (lf 891809487940616224) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 891817184522125344) (lf 548869)) (node (lf 35736342700049) (lf 131950456062064) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729796874311) (lf 7822338316140471222316) (lf 57729796874311) (lf 57729796874311)) (node (lf 127558517031076) (lf 891787497707929608) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 352267) (lf 3375481) (lf 7674737351848366751806) (lf 352267)) (node (lf 130303739125925) (lf 9150539907251877609496) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 8486511179185817124916) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 6125012663782550487052) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (node (lf 3557187605) (lf 8265060165114212745244) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 1008923970718318664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 6125012668180596998164) (lf 991349) (lf 991349))) (node (node (lf 48929945346057) (lf 102263642112058) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 123158993305676) (lf 12953575583) (lf 12953575583)) (node (lf 14967005387) (lf 1035945570495938646) (lf 14967005387) (lf 14967005387)) (node (lf 3211543) (lf 7231916392896497319958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3375445) (lf 999913472794427424) (lf 1597575)) (node (lf 12013854883) (lf 117657945423896) (lf 12013854883) (lf 12013854883)) (node (lf 12175202411205714526218) (lf 94566456573996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643271) (lf 7453367386077380771848) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552835717) (lf 3383707) (lf 8191327254005001420868) (lf 112711552835717)) (node (lf 7449468971) (lf 116558702215196) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 8855355991966666555450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110621361574202983892762670) (lf 936825693675978764) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190542357) (lf 15436177510) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465551376534) (lf 126455380754476) (lf 104465551376534) (lf 104465551376534)) (node (lf 9076798002144061571270) (lf 131949851967560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 891794094777696276) (lf 2039929) (lf 2039929))) (node (node (lf 972861642219094152) (lf 116557561364552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581232) (lf 14362329174) (lf 1581232) (lf 1581232)) (node (lf 14832804045) (lf 1080990362862747750) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 7674737329858134196246) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 7969930279830390702118) (lf 10000343173)) (node (lf 1324114368157466630) (lf 810731500642664472) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249124497688531337228) (lf 8486367063997741006900) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8781695141208057757862) (lf 8191327221019652587528) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187975) (lf 83571943997464) (lf 8781650087062056714310) (lf 1187975)) (node (lf 62125695688749) (lf 774704904928591900) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 8486421113790339317824) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992432) (lf 7231916387398939181068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136348821) (lf 954857688331354156) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115755) (lf 12080627764) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882073) (lf 1035940072937799756) (lf 66526426882073) (lf 66526426882073)) (node (lf 1941725) (lf 7305793440084505690132) (lf 1941725) (lf 1941725))) (node (node (lf 18143888187405) (lf 1080976070084001868) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 6862999537914772619308) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 936845487771353136) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 765696601867157530) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3244399) (lf 7305766433879904206896) (lf 1368199)) (node (lf 783720904639398026) (lf 918817891968155672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 8486421107193269551156) (lf 5436465227) (lf 5436465227)) (node (lf 136355549880550) (lf 7674512144379207122956) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 2214731789) (lf 810733704162213916) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 8264979100320919928860) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 9150593972437638709312) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007735) (lf 8560226075896518934540) (lf 1007735) (lf 1007735))) (node (node (lf 118207768879251) (lf 1116991672695062580) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124061) (lf 126456722931776) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509721) (lf 8855473099850629562452) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227913) (lf 8781343815899115896854) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 8486340038001930223660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 7969660047360073564168) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7969930273233320935450) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 1071961172301299744) (lf 286739)) (node (lf 87046201075363972919787536) (lf 6346382606463792283672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259986953) (lf 9150503889449974857772) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273482311) (lf 7231871349203642138632) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1400971) (lf 3473785) (lf 8560262132181328658494) (lf 1400971)) (node (lf 792728653582860428) (lf 9150548914451132366872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 1116991671688314932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941677) (lf 7305604284502109274124) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 9150620974244193681436) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 117656200593480) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 7231817312605183361044) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 963875882433953856) (lf 5972893717) (lf 5972893717)) (node (lf 1581121) (lf 117661971955796) (lf 1581121) (lf 1581121)) (node (lf 122060556353738) (lf 9150666042126304673878) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326231) (lf 8560081966206000955414) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1044953867785797664) (lf 1335443)) (node (lf 8338730055520019054755) (lf 131951596797976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 837768491569725492) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288199) (lf 8560172030501967134728) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7674755370644922777670) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 10469851164) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 9150666026733141884986) (lf 123709085556881) (lf 123709085556881)) (node (lf 131957436235950) (lf 1071933684510359564) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117108257235091) (lf 16107044875) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252682260630) (lf 11543756844) (lf 135252682260630) (lf 135252682260630)) (node (lf 9076798002144061472918) (lf 954875278302806092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 1044916484389994516) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404098780955983101962) (lf 123154631229512) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701911) (lf 136347898544234) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 7674755344256643710998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8560262118987189125158) (lf 11074117765)) (node (lf 15503515811) (lf 8264952076524132401176) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 864790092957876276) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 8781695088973470040072) (lf 1908841) (lf 1908841))) (node (node (lf 1302667) (lf 1008889885857349639) (lf 8560262138778398425162) (lf 1302667)) (node (lf 11216124826914795126800) (lf 6862999529118679597084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 918839885556187200) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 8560081960708442816524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957885309074) (lf 1080958477897957420) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550665754) (lf 116560715481146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 9150666036628746534988) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529086) (lf 7969885233938512265236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121506572181645) (lf 1008922873824018516) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758931139) (lf 7822230229749414133804) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 909811792090497050) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 7305793455477668479024) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1035911484024619032) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 918833288486420532) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609034) (lf 8781316788803793485836) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473609) (lf 954848891969896476) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 837755301054070812) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1116998269160849472) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007699) (lf 8781623033578455236620) (lf 1007699) (lf 1007699))) (node (node (lf 10671546515) (lf 102263641669690) (lf 10671546515) (lf 10671546515)) (node (lf 4094074925) (lf 12885934144) (lf 4094074925) (lf 4094074925)) (node (lf 136903762026649) (lf 1117009263874359380) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178765) (lf 891795194289324054) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 123154631311456) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 837764097147093036) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 936839987327189024) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 999906875724562464) (lf 1106053)) (node (lf 2885984291) (lf 9150287705672744402968) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 9150539918246993887276) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 7674611221371986198536) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 8191246189211708604484) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 1080947480969691160) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 1116991672091082804) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 738667307118886924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 1138760) (lf 10403111059) (lf 10403111059)) (node (lf 12148048020) (lf 98967589650476) (lf 12148048020) (lf 12148048020)) (node (lf 135804250415303) (lf 123153758814280) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 7969687075554907602964) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893705) (lf 1008911878976176192) (lf 5972893705) (lf 5972893705)) (node (lf 35738356162593) (lf 131955623329876) (lf 35738356162593) (lf 35738356162593)) (node (lf 122059885199514) (lf 1080987063388291168) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326235) (lf 7969849206241004863510) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3424599) (lf 7969930278730879074340) (lf 1089541)) (node (lf 12148056227) (lf 7084324427007554584600) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 837768493851426868) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 8560181037701221892104) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 702645106632753163) (lf 7969930297422576746566) (lf 647185)) (node (lf 11745452199) (lf 6862963500321660567580) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 963875879145504832) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 131407076245678) (lf 6494019602851450667020) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86321931657349) (lf 1032199) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120606745) (lf 112162266251316) (lf 8120606745) (lf 8120606745)) (node (lf 48934106603593) (lf 963882477557563468) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708339416) (lf 7305676346494193844244) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12550643867) (lf 131948912115719) (lf 12550643867) (lf 12550643867)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357932668928030) (lf 666609718919331852) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260711) (lf 8191291199919214952470) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 7674728333653995716650) (lf 13221798021)) (node (lf 58827831877675) (lf 864774696171208728) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1008905279020531764) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433735) (lf 1035911486239457304) (lf 8781623070961850581072) (lf 1433735)) (node (lf 132503030849709) (lf 7822230220953321111580) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623764) (lf 954868681233039424) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057856689) (lf 7969876222341210996748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 864790093830291508) (lf 1237015) (lf 1237015)) (node (lf 104466155454634) (lf 131953878499386) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287234073) (lf 963886875604074580) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 7969930269934786052116) (lf 3227907) (lf 3227907))) (node (node (lf 120956816359564) (lf 1117009264881107028) (lf 120956816359564) (lf 120956816359564)) (node (lf 13758931077) (lf 810742498040643628) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401054597152) (lf 6124949611188743929864) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 7231871359099246788634) (lf 3522869) (lf 3522869)))) (node (node (node (lf 684626317392527492) (lf 3457393) (lf 7969885249331675054128) (lf 684626317392527492)) (node (lf 24741897609229) (lf 83571340017688) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 954862084163272756) (lf 7449731143) (lf 7449731143)) (node (lf 109412288176132714901618730) (lf 7305586270103599759372) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5436219409) (lf 1035913685262712860) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 7896071240443822080028) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1117004865827602504) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 7231799298206673846292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 954865384912748602) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 15033172040) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187843240088) (lf 1117009264277127252) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326221) (lf 1071939182068498454) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 1117019160485757030) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 8486367059599694495788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638225061) (lf 7969669054559328321544) (lf 15638225061) (lf 15638225061)) (node (lf 3547567) (lf 1071950177184858144) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 999907975236206624) (lf 1597573)) (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1008900881645305900) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798918) (lf 7231916385199915925512) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293082253) (lf 3473789) (lf 7969930296323065118788) (lf 95118293082253)) (node (lf 4228259887) (lf 102265050841116) (lf 4228259887) (lf 4228259887)) (node (lf 62127843385361) (lf 918836583665827898) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324303) (lf 855760899175350284) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161240211) (lf 14362435670) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 112161729380396) (lf 12819161239) (lf 12819161239)) (node (lf 122609976631447) (lf 131948912394312) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 747678904554356756) (lf 2040055) (lf 2040055))) (node (node (lf 119307280490633) (lf 1116998270033264704) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953567408) (lf 126458199326806) (lf 12953567408) (lf 12953567408)) (node (lf 1810589) (lf 1117015861346893920) (lf 1810589) (lf 1810589)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 7969876236634862157862) (lf 4630585349)) (node (lf 810742502000967812) (lf 774702705905336344) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 864790089333997620) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 7969930263337716285448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 810731504870522904) (lf 8191327255104513048646) (lf 647199)) (node (lf 16040452263) (lf 7822194192156302082076) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1080969471201968192) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 7674611223571009454092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 810742500255236140) (lf 117108257235077) (lf 117108257235077)) (node (lf 171531867521048) (lf 126455917625396) (lf 171531867521048) (lf 171531867521048)) (node (lf 66526963769431) (lf 9150593979034708475980) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 7305703368091958116372) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 9060728904) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1032298) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 1044912087619141644) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 8560262110191096102934) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3391851) (lf 8781541985277836836906) (lf 319495)) (node (lf 96218878664867) (lf 8265006119719660945432) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898132620) (lf 98964502806580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145191) (lf 7010429357724455305228) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695919) (lf 83571944439832) (lf 8781695132953935151192) (lf 1695919)) (node (lf 132503030833297) (lf 8855247889082935050268) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 963875880487796800) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587504) (lf 8781541968785162420236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777027746147745798) (lf 1035926879402246196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855786745484361882) (lf 112163071557696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622509781) (lf 1008922871877861460) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 8781623037976501747732) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 1008923970718318603) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 7084387488397454164012) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958095056) (lf 5534689829625983565832) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309881) (lf 7305703371390492999706) (lf 3309881) (lf 3309881)))) (node (node (node (lf 83572548509830) (lf 3424627) (lf 8560262124484747264048) (lf 83572548509830)) (node (lf 90673421238059478307602444) (lf 9150503878454858579992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966989007) (lf 8265105214304626065460) (lf 14966989007) (lf 14966989007)) (node (lf 7315742765) (lf 8559964867118130970636) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 1116978478555529244) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 8855301932278463594524) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 116555346772040) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 8559964871516177481748) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 1035930177937129530) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719620923834398) (lf 16643981384) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14967087315) (lf 9150593984532266614870) (lf 14967087315) (lf 14967087315)) (node (lf 3260687) (lf 8781397859094644441110) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 136348502524010) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 864785694911365164) (lf 48933166964805) (lf 48933166964805)) (node (lf 15637979301) (lf 6125012661583527231496) (lf 15637979301) (lf 15637979301)) (node (lf 3211591) (lf 936845484885409824) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c400806f000e0f8a933c0c30ef21df444988850ec620041f19265800e01c2931c55f07b52eee5da8bbb0d3a2f0a930c0670562038292fc415094148de15f923680eb01d48fc820ea4bb171c253525b8d2a348a3fcc8930ff20f2a92bc46700b60ebc92b525980b6495e20483e4a4a7494c06152559036128a929c77d0ece01c23c1c7830185494602d817f02b9493e335842ca2171734885475980b61d6290ac17f242949363bc80c2a497030c3bc889324931f1c923c39b05a509168cc8244a48b06143dc52438db60baa91dc05b247549061a4837aa47f1d9c3e5523d80b601d291dc03d00d948e60bf80ed053a1ee291bc63f0d6d48d602d803f083601ba919c39705a548c61ca837ea34b173425347b980b6475c42187b90486003c00291a4a3af016c3b5878d23ad46fe8df8248a45f1d2c1bf47ef90d61fba916c6db05cd469e06191a7041d48ae13782e28f83210c3e05229856a1ada913c06503ee14540ba47fb910a1fea403c7f3100d1d763ae80c2a44b087c11f477b8ef6030a885c0c3094e442c3bc5223856a1b72910d1f90415487e029921d843a08fa90dc0c905c54866085815aa42f0acc1c64259810e09623f1c89b0fc5485602d80ed03ba082c0ad9213a39a1e92908c6610e65444603180472221483e31983f8a3db022c07d828923d91d6e3ad8824a41b1d14444889b1131482e1ba83a28ec31d84417488b911a222a3c0c7810185482641c884f115d20a644d88288ea31c5c2d78750912f225c3a252078da21aca452c8a7114a45e2902c2c5074d480e24080e0a403011c03e51ff809201f28fec21b0c36092a8fdc8850f6947e63d28767910a1d9a8fbc17f041547d602e80c32392058a8e9c0f701851f8645387e08f7b1ef48e982ce8ee322543b850f9a3220b3a43ec6f70e8a43e443e51f3a3de1d428f8c70722f247be3a290f91149227644e8744a3db013c05451e1810e017c10d91e104b61ecc8e3c8950f7946fe8e387b48f63017c8f0475d8ef2224c3b7475b81861d743c147558f621ee43aa875b0ec620148df51eb8efa030a3acc0c30ef21df43aa87590ec620048dfd1bf00e147a61d591e781860f943be91e5910a20028f1c7b9108620128f0c21b0489477e1d7850307d5477608591c4a3b7012488151d980ba03bc0c2878981861de43be87550eb21d8c3c491d780da000c0ad51d58092443a8e1d1c30185474e44a87c8a3a3024423d80e0a39f472406151c5a38a030a8e6c8850f11472e079839b232547263c491c7910a1df28e2c77f225e056a8e1c78123830b443e7c75b0f9d46fe00383e48f0b224c3c251bd80ba00f4076817f231f01b4061918f0ec51e564358794a3770f1c30451a1a3421ec28dcc1e302b546de1cd82cca36b224c3d8407780c601da3c8c8950f2146ce44987fca3631d543d0820ca35f021c14d839b235b03cc8d5c20b2353030c8d3d18f0f411e2e3c5886b0f6d46960ad806d23471e148d0c8930ec5465e0479196a33f1d6c3dc519d857a0cb28cdc8a910bf226c42f51998f72030c3ad8780a32f0ae413451958436090a8c9c2cd2323030c3e3918f91261de28c6c067057a0874129518b915a21de363875f8ebe21da03cc0f900f14626387874f21d743ac3965187803e00cc11f51858096440a25dc5550936195c25d51838ac21cd28c0c22704521c123b0c761112145fe10085d2a2fb05b4196517b8e22195439651798e1e458a8acd1590fc11f4e44d87d2a2ef04e48b951758e320f84283517385e60c4a8b8c71f0e6945a68b485d2a2df088c01a516d8e3a15a439a516b85ea0c4a8b4c829113621228b3c4c30ac645962d4813b09d9458e39d8750a2c30bd40a08312a2bf16743a4515d8d320f8485e487f90fe1bda415c88d1055198e331915b8e361cca8acc8a7110d1cc63318730a2af141c4138833914e20ca8aac35906b60c0413347d5911a1f528a9c2e105b20382050c5ab014207528a8c2b904c9453e15b8266a29b1cec3a686c522972294453887089771cb42e8888b111a212a259c4b3019a12ea8a4c6030e8e13aa8a3c7090a6e12fc26a5145803600c41ed514386b20d748a0c08f043e0ae4133513f8a4a1474090407d80c601f289ed13d203a101c812513d883a102c80d513ba27638fc2038e32a27744d4721840b1c6144e616791378f62224c3e347eb91261faa89ac41d080a38da899c06907ea1c841f95131900644be435878aa25b0fd4313c6270c5e1c12895c2f5062144a606980d90069088e11082230e09449e034848307e5449636e86e5056a448e24680e09ea31be437f852a9dfb3d6c77e84fb1ea1448638d8736a23f119c252511d80620edc1dc8153061e1c1241fc893107d446e087814ca233168c23151178d221d2288ac47f0971444e031911181fe01ea887c06300f544363fe910b9126206a297c2b50d6914a629786fb0a51442623e910780d20ecc1fa510588fa12e2881c063020201ea880c06308fa0fd287fc063020201e287ec47d07e543ee11e8237006943e64538896a1ef0aec13450f5844a0992879c27b21e31d143e28879113d43be34890ed8b461d22875c88721d3229c4524d7da1d2358429c8d7ca1d314fc2a58d588993131c2648034a1cf19fc5dd50e584722d0a871c68305921b32870cb630a7e2d92396c7070e5934fe24b849b1a7d) (ReplayFast.packedGroup 6 0x832989c11d05ea06f2988c0ff261f012c887530d8bd600d2985c1e902b54c2626585990b7a163a983c0eb008610fc04d5305837a047c2c747bd84e2085c3de530385ce037c25b530181fe01fa97fc17700fd432e27a85b8a16342c42358475215d42c6865846921614bf631a863b0e094bee3478294a5f316a43a443bf877e0ef438252f7900e0f8a97ad1a104954bce90c878b04854bc642085b8a5df0ee41ed52ed88fa0fd2975c1510b520752974c4c309d54b9e071910ea5cb085491d91a104854b8e24583f4a5c30bcc18852218b564882921c10324854b7e235884ea5bb01940fa80e0a5b71db441284a6a5b3006488752d78546086c043805f25ab47ac8fd8242a5a70ad417152d1856a1b4c17352cf8db21d22966c28b0e914b2e072803900d94b262d38748a58f0e34962c2fb06b94b0e15981f924fd448e0fc9122a58305340aa811306214afe3448748a57b015c1ed529183ea019494852bb8c1a0fd295cc17500620fca953c20d01321e8e3b887a2869b4a9c1a652b78496004c1f2529b891a4a6a95ac3b307e54ace19192b186361c12891c2c122454abe3c58248a5034a0493852ad887e0262955c52507e54aa62e7820ca54f1f8444b52a587664a8e28883f2a5430ecc1ed529f883e48f289cc29d0c261af489c824aa53b140c0b15255909e495294dc2c10d694a661d983faa52f1d9c038529587560f92940c7b70fba0cea93ac2c124bf122c07047bd85361ef412d5259a4e21e2c8dc46f790721bda928c7852371115607e84550159493e0c6806c87730ee41db8704a49b01b48d191b8a47347bc3a65233913247f642685d09033206444c51f3809201da8f8d1fb24e1478e0bf91b8a3c309bc947432f82ea1c941944327864e1bf419751dfa3c60f928dfc72b067d01d602d80748ebb020c3ae424580be09128dec05f237d469639d91f2a25b01a4896511d80aa44723aac0610ea946260ee91bc8703017c1c0513b81e2497a89ac46b2349229e14f92329147022492748a1811249d22ddc4790b75227e03091fc913711c48ef48958e7647c2449c64f227505e60ee817880f701a403d488d80d24a02442c1dd24a1220e0ee923890ff11a492c487985464782437c73b231121b620f913480e3016c038406d80b601b2039c05b00e501be02d806e8cef1cf433b46738e7a19ca33ac73d0ce919c639e86708cdf1cf4337424380be090a04dc0830135096e043825a835f02140d741b1810a06c21f3c06107cd0f9603083e4812f020c04b4429811210a21f1c06107c50fae03083ea87d301841f4424780be091a124c05f0491058e02e816282bb01740ae415f80ba057a0b0c05d02c1056e02e815a884f0224213442b811210aa04cc08301310c36385830c89b71c2426d44d98e12136226bc70909ad0976043825c885b0224216474d8e761d321a6c73f06990d4639f8350869f1cfc1a744d58e1213523a7c73b0e9d1d4e39d875290d7223443f4853911a214a41bc88d106d219644d8882902b226c40a47c391361f0a00ac8850029215e44288568fb722143ed484f91264932404c89310c91fde44988088fd31fdc3f447d78fee1f5a3cfc7f70f3d2136427884c9073213c41c482f909e20ba40cc84f10311e76427879c90c721e4431485590f2215240bc879102d2176453885c90a3229c42847f38fe621ba42dc7f310b521163f98844907b1fcc41e48258fe62092421c84310d9216642188588fbf210c3ef484190d6210241dc86b10751f7643587dc8f4f21ac3d347af912a1eba3a2c8a30e8922664508744910722643a24881913e1d1237bc8830ded1d5e44086f6802b1d5c00a4f2981da016c794529386920794152837aa4e3017c93851b9821601748dc520f88fa483a3a8c73b0ea1460e38e9182a29f023c8a75151811e454287ec06921f9441608091048163022c05840ad811602b221ac0910869094e033825284db023c1364265811e0992133c08f04cd09a60478268a1eb023c87a426b811e09aa1fac06907e901fe031807e8157022c05540a9811602a2057c08b015d05d60328174837b02340de43f780d20fda1fcc06907f10fce03483f28e631c6c39851278776449a948c2c12405488634687489e53488403640758b9e107c03a47c590f21f12752cea5038607047324ea59d4a0714794528f853e03cc1cb82cca427484c105521983ca017c90c4079808a018c03c5241804600c41fa43fb80d20fea3f6d1cd0fd9474e2e291b1899616523f8c8430fe1465607792448f6b0aa402f81e524821ed48ca4381855207941a4919507021ed63da88850fd920463f988108ef303cc04491d30b9e46c43bc4179821205e40ad51138092444a946c30b16894a2e2469260a513059409052878db603fc15883a305d548de2459236a1ef023c87b528585761ada125c05f04951dfe07c8045221d030e3bf80c2a3a7119c8e9528381fe49ea940c10308fa038293fc10324fb11fc070527b804a007403d475d8eba026a3fec6bf09451fe63fc87fca4f346cc3b1520f80ce483a93bd213041d49d61d7924ea4e710243ac51bfa37e030a938c2a3232949be081926aa4db1ffc405c895101549ae04782af01c149a602d80c30ef2224c3b18071000a0912932c2df01c116ee3a585baa393016c9324801818647240ae477d81861de43be8893110a)) (q (ReplayFast.packedGroup 6 0x6440c28f70a94317a432446f78e321bdc8ba549f897e45d42e88833108d52763308924a9371da4401840907c6001c037532b83be4caaa4cc29d0489525e3aa824aa92b09b4a49c2fb06b152462cf81d6a91f0eac1ff83e2a91b0854a45c2ab049552262509487a52e207aa42c04b00f91fee3fd880ca90744a41fa49818cd62602a40c63328050a0e1128283229d51fe06680cb0d6d46ae0ef8395235551f63d0820aa8f70e4c169547983c6042c0b1547780ba07ac3c0547583d204240be815aa8e70a8c125547183d2058aa37c333168912be25785dea5634ac4298546d890e0f0c21a48b5916a232c09588be91df51b4472812911dd51b6093812512b551ae032817500520382a34c06704a600ac07054678e221cb2a32c4c328c71c9438254618b4a177aa2fc4cb0b1e4e6c298545d8e1e1cb2a2bc37328ad516e3a3945983aa074c02680aca71b181430180572719515e342809528ab220440b8446a8a71c94293545180a202c2a27c08b011e1a3c11c82948adf15bc39a544d811602340e852f5a5ea01c2a25c73b131151262aa917aa88f20cc2845445892e1b12a21c091011a167c2c95441a88239ec21c8e74a88310ec21e8f9ea87f1264919543d85ce0e9aa1dc0d3019e024404686fb0b8a165a9c3d3df0ba515962b29386a85f168ca175439a1d21d3aa16c685285950de2d68894a86b1c04188542f8d1250ba4a6c67d12991f9e045808f05ba1f9aa19c5a10abe4db2a18cf1d0386395aa17c091011612b422f4f2184ae3a260478e89285e070c0e28f20a85f3a24045808f1cb6070474d542d8cfe2712418c091011a166ca1647d78fae20c2975c08b0052006404692eb03a150b626285949f8f22043af86c48fcf1a2c14943518cfe095c1a8867110c61f9a784c87711013a26045808f011a3a247e381c71e11506e0458293018a0baa99bc46f266d3f268f7874e869b1cfc1b2834c9e4719ec34089c49d3f24fc33f8960929f253c4fe86831299253e33d867f129d3a2e745941b1e46071474f4e8b9d163f22a15c3172853444c1d354278972117aa12c091011a46c2a11c59f03a95086045808d0b4a07523b0c76109ad507e06980c509714d7e9af889ca83b4e2426a4e8b9e1a071c745541b8382070c72f5419838a3aa2a0bc2b7044a094aa0ad2352827468c0ad54118562500aa07c0510159503637486f10a0d502e0b684c309d614ac2968489220d502639d867f0d3a219445493f0869b19fc12b834ca80f08ac1168704a80b021c14d8780a807087412954018c360fa29ffc10b10014ff621a93fb8b3a4e8a9fcc08908e2213a7ebcfd9087a3f5a9fbc2a903da47aa0c3c18702c14fd62e485b8a02f4fd42e485cf202d4fd685385cd20294fce0f8835503794fc638a874ea7df1b6c23e84b6a7db0abc140821f04c922964528886a7d710ec21c8e60a7d31b1c9f3c75f111d4c8699083e2a7cb39a40c38e508f7b19ac3de53e380a605429f0c4730cd603ac21d80990ede1fdc21553df909a22629eec08f057203829edc1090216394a400c05d10014f6602b8034a7af17bc9eac7230e094f4e14d821704e2096a9e8c4770c220f929e7c0df019a4f3693d8252a7971afc16953c98a224f1e24483f8a737120c9cd51cf83ba473c0b053c586aa45429e1c2b105cd4f0633893bf86ea09541ab428d851a0bb607d80ac85cb0bb406582e4a77b0e0c17d8356a77712dc2ef53b5a76a0e9a9dcd0e90e994ede61e836f17dd4e5e2d09396a76b4b0c2f153b38b4a4e629d8d20b27554ebe25f853509ad4eae25f93aaa2d312fc29a85af22d2135a9d6c84d115d4eae29a875109ae20ac45553a98b4a17729d3c5a10e914e962d084eaa6a31c7c9a853a3899616420aac1110379053e0aa801b029d4e8634b874ea73f0f1c26a539d898a13aa9cdc3bb07e94e663478748a72f178c2ee83a725860e8a9cac6870dc94e4e440875f0d994e4607e80aca71f0144227938d876a0f6a9c5c7010c114e264178898a70f1c7439a53858b361314276439187221d3a9c1c2f506b94e0625f882909a94dfe26284f0a6fb0f4c2784673912e2174339537b82da4de63928530a6ef0bcc9b453758e4a0caa9b9d0f104f94dc644088630ce94dbe37f86050c06015c1db83daa6db130c276536b87a618229b4c72502da0caa9b3c5990e914d9641485af109217429b1c72502da158c29553618bda00d29afc82b09ad4d7615c838ca6b712643408442a61b17b4986535990ba225a9abc4c50b1d499616b9264a6ab1a1c3a4535385ba0e9a9a8c6650e654d3e16e83a4a69b4834396534b85e20d429a4c21f04cd4d1e4458860a68b11fc25880e0a687017c40291e5233e47ac005824aa6830224239884ea67f006c11f533d8b560284070808b03a94cee2ce85948c4318843abc8550ead025e10587a3012d4ce602880aa8ee31dc43ff5337875e103c99ac3e524f201c2762c2a1055a3b12846d07d053e4232999c05d0a06226c8988162a663010402e80e7265a05e4997c7850edd4cb60e38096a6570a7c1cb837aa65300fc077841b00e14c9e14f83970f021fc41bd40e981d210f4021809aa64b16940eb5323807e100c1f29321a4f201ba98fc2b50daa1204358531d8b82132c2c7531b83de045c0de53198d22118298bc0cd01961aca95fc2b3257e0b9a98ac0970f46) (ReplayFast.packedGroup 6 0x2be2573c36306e22b9a8e7c05d239d55d630b90eaa6e31cf49b85573840a4f7aab8c36306e22baaab7c73b10ca2224a2e556d95be0d9c61c4afd86e20da457e556b95a60db461f5557aaae30b41b38ad0989331241b8836915e9312656b836d18852b7656e836d189155a629e8d56aacf443c0d05565844a0adc136556382560814796556181960324136802f0379557e2a4854b0a6a3432aaec5490a6a29aaaadc36306e20da4572555985761aca61bc73f0e7a30daaabc36d06c22b3a339c73d0ce555562a4854b18b954a661b836715b9324639d873d192152260789488a62b039c98a407581e201d2927c403249d4a9e07392a6a93703c4a4d547b853e51ea1a8c36506a14f2e07b93caa7ef017c9fb53f588d64fd2a05c563281546de07991b6a66707ac99952f385524bca8cac29d232953b62489528a9b3103ca6c54eba9d653b2aa5c1e7036151be19c946ea80311dca0052ad81d64ab29f7c10327dd48b6081922ca65b0104996513581ea44d2453c0f3114d228623788a08b7707b42dd489f854e227a44dc0611135544e2cf954a884f119c213409980820262a1dc71d28754f0e07f93c282f301740bc407b81fe01eaa25c6292a252536342894ca1eb1cfca255057856e43d270bd05920ae100c70b5547aa8e55440565553886a13141da84f0aaa3007400f954f84ce037c21a554d8c36525aaa5c1b70b2555260db85910e060d72aa3c0cb019a099c0198434a54b1224952554589321742aa1c2c50749550617d8328aa7f4814366553d8e261cb23bec77d00020034990553b909e00341f15539a66a091aa97c7010c91192e0bf864aa49f0eac01f952f0ec646cc8da83e50182092201dc185021200ec927815b017a02cc8d0c249234201b2927c03b0f1a44bc8cf8769049202d49275537a34601baa9ac70306594876024921caa670eac1f340fd81fa02ba947c271251d54c624382bb0d61525e99a9496aa5f0614039552d842a090aa0cc05302a53f4e60986831ad93a5674a94191fa505f67798df702fa379a6efc5a109d9063e38c87130e2e36a20c4cef30312063c6ef552b82061782a94c40929f5496e68c925b1a39346634c86971a31549e39185e90c8554965bf865116f1537653a865114dd224ea6e8892aa4703fc17554e986ba0a048a14a57a9d230fc19b8a56a9d30cd419c8a4690db5374721886d1c915376a7494dcaa431e2c0b046af8302042c0e180e70d5d547e10a82a9048554762628590aa371c141dc95198be200d2875c70f21d61d32213c3ad0872109aa8bc62b25c5453e112914eaa2b0aa48de5213832203b403646af83ba0e54909815a8d5b1ab406f86aeaa271be437f91810562094aa88c7af0f65543e29d85410a8e358a4eec04b00ed273e00f83f2939727744e7853f139527762a5853913b9522e30d948aaa1b169c278550b87fa3902a84c4bd0a614a9e02092a6aa0f0854a4c53dfa7be175aa82c5db0e91540e11f860884b309643e09404812f039c04b5501a2620faa74ac1c703823a52a7fc1eb29fb140c0ae54fba9f6105420d90baa9f7424c210909888bf167422f46f7897e1bda04cc1c701ce0262953c1c7254d53e630194f78dfe13c2a7ace051c120ff47034df587fa37d2a6cc40729b153ce011801702a615b40a5475b8bd2180a252c75b094953c6077829d109e20043b1800300d953be20584171c4953b6a76909508464262a76c41908364302a75c403081e103485454e9881a102420790d4a9cf086c12247b185461ec2a05c7252815539671b83ff1c5d538e3458748a9c3060c0ee820e9c7338e421e8ddca92706dca494027804e005c34683daa9bf40442049012a9bb537420f84212181537685b84232175536e40191e5225e47ac004815ca9b3100471454d78bd21812a6ac6ff0df214b2a69c8ff040a2672a68c6670bd21822a67c80b0f65192e15487b88c8f192c37c8646a99b169c9b654cb9caa53260ee8e50a98f07747e254c58072463aa61c00d07d53a3e7478fcd038a3a8a747c1c703823a3aa60c78502b54df626185a726f952fe387874ca7ff0aa48e74de383c64ffa6f0d4bf1bc6373c0e18de0a97f52fc6ea81c51bf952fe0e381c11ba552f63448434a66b004c0029334a977048c0d054b98d0e180aa51c4bf22e924b603280632945144ea548513125a2482726c409080e3932a5bc06900ca018c71a81851f5552d638e8732925b199448a849b125952ce25f84d4a9631c7ca52532387564c8aa57c06900ca130c2964df980d201940318e471bf213ec71a45138a2645c246cc4cb0a5923460c48dec8a27234428988d8a9473bcca51818b295b06046ef54a380ca3bcc031949d9bda05f46f14ef3832206340c28ef2a093092c3c581628a27036406a85c50a26412246cd49d11a2036406388d9096a4b2406c80c709721a2425a48d980ca018c46c549d91a205dc2ba871d20931ccc06c80c7295a528a46ccfb7030a3902468d49d295214cc824856911a2237c38a85d1108e43a43a686990cca2362824d4a9293a035406c85c50cca183406c80d7018e01a403384b90d6a412485c861b21b55276a4e94a8a95b199425c54aba2c647f68fe88aea9531c7c39948ef8b3e06dc0e948b591de22d2a53c59f0e914e2e9c58310a94b019c03282f30659528e0328063294637d40c08e08a947))) (q (q (ReplayFast.packedGroup 6 0x457624b915cabff088c11f4c6585f63192afec68d0eb557ee2aa86572add113e34986c68787193c30342618b3e09841e1868d089d45fe6d58683184935266d68683184d308e2d7917e9817302c6a4868518454ee61c183a2a143225c38a86990b5e4ee2605c6810d06302a720d0a12172100c72055f9866e28faafbc53f0aaa34225fbc36f17ed2fd61b78bf4abeb04ec2bd4c6598ca0d5aaf9c36906de2ff2af8c7230be21c12af3c6ff0df6579a623cc4706d62f52622cbd306d63112af7c35d06b257b615c8266abd712542e855e985f65192af3c24f0c994d36383934cabcb107420b840b21254e5e2b69396abc31a1c2f4865f0c05087e10f95b58b364d526a3c70f0e22351aad6c7210e09567e391951aa337166c262805700a613c2116c6870459335e34e8cd723364fc2ac9c2fb0e3e1c12abbc2d9074131de17d835e95a331dc55a836b15a155ae1b4837106de2ae22f2c5e50c055546627833914a5553e34e87150e995526183887c843f1a1c10f55038a0639aaa5ac5af0e9951b638f8328843f457c10f54498bce1a74ac753618c1618141eb9360a83b15546295223a4461b92914d2290dc94e7e4268839105e1c5c25f85af2b3d113e2ce81b70b221bfc38191430c12113c0ea537385f64dc6391832ca58b1994a5a42858dea0f1c142830ca50b132ca294d518b1a1c12696c709283928460948a109a574ef41c18c6499e3454c1d34c65a29e5502058c04f016109862cf9548843f087c130822d086a4ef4632422d8066007c1164c6581be03341718c6499af179c34e866e999f19fc33e8bcc990f040c1714c7786e60db45e443c3aa8e06dc0ea421f84c20f0c10f4c6785f60e0c1ac4c51812a4dca1e1c02f0062553a10fd551043e00cc116c3c3076a540a10fc435225208b410f8b6987b61822584c04f0155218619a8b608887124422146f188f6177a33bc335175d098613087490b0a4b12339caa115620cd454e42858462182a130d36704c609848af94a70ce60a143a485850cee31dc6b783352b6a335a33bd35304c61bc4339825518921094584870b0cee34ccad68d688cef1c2c21286772b5a335233bc4251a6a34ac696867710c233c44459448961355f463095ad18e919ce33286f12bc20a0430283c328da10d423d86dc850b0a143398bbc8de74de4a29816d0af919ce1428b4126a6136619a8b6887231be43014285a6ce098c8af94a707221d242c2828526a61bc421282550cfa13643848673190d1bc66338c6f00620a0463284348ce7109412a867d09b219cc1408c6f0de61c2466795ac8ce7109433e84d918ca1bc421a803118cd0a16131826126a61094142828118de2e3462882550e2219cc34e867710c622b43a7837529290a1663284350062007c1e183b518ce054c3049285050a35445798335161135460958f1b26e2354434e8d44a6e319cc34e8c509e373c6c79881c31cdd333e1b48aa0990f2c0458783692b591bc6379867d0e1256b42f383692aee19d42a58861111645ec57844d98e120dc409593710de21362633c5e90cbe1814301823b076a44a421a4c51866a331a374c33516bd19ce19a8cce87234d4c212915f2bb209549b38c670ce6529c6288ae32b6e0a043748ad107225714637c5e90cbe1812374c2550dd1319e8af8b3698a309548af95d9294e10943a4859918ca10d41e183b518a2180c339865f15c656dc37495c507222b42632c47b2b250e46387869d0cee218c1c846e995c656dc1b68c450a961ba4af295c48dd3109433b8861111645ecab546738cfa1c24ad686730d261ba432f95268dd31cf43848899105e4dc43788c8b190e152c9cf86e898a310946378c6d18ca152c6288c672bcb17a432f938c98a319dc430888b22f63142af1c47b0869578637286df08f64a12ad6c67d2b59577e29c854f1a114e269c484daabbb0bec9eb55db8b5e4e1aaecc3bb090610d2aebc103074957563898d8ca513081481646e98e0e1cf49b8889d0bca1ba444586030c9e1cb257ec12f25112b7657e8adc89b31cf4384889d26e21f5441585e509b1326e1b18c9aaba70abc1365595ab2a33aaae8c1f10719573e018801f02a1573619a8b6eab9712b42ef5571866a0cdc52d4a61866e0cd45304a9999de0ccc54c4391915a0e42a94d5712a51572624885deab8f08b410f8604ab8b2b6c1b68c46ab87152c2a78d16ab83152c2a78d1099db0cd467655bf8ca2519aadec54b0a9e344aaddc6570e5946ee34c865110dd335619a8cd48de70cd457d44d98de60c3426c8231237556e61b88369160156de570836d189956d61c19494ab670dd43a7471b8cc217a438d475b8cc21d6aad8c49b27bd56be42f88730d8956b62f39370ab5719848ad55a98e2a1a643a655a782060baa38dc71b0c8556961b8836915fd568e1b883691605346e34b869d1a3555762a6955cab4314fc2aa8cf8ab3f135428383fd0ba1567601a83031127133c382486d912621b2acdc10f06595666267817126f1565e07b9254ab2b0cd45de5593890e1b829a5c3632695564619b8a2cab1f0f8430f46778bce1a7433b558d905e2244a2e4d199a32347aac5c3f30c99562634b886eab0f14dc69055858a9214d4684558395be0db46254ae395c60db4627558187ae55fe11d8608aafb1c1c3848c7aaaf71a649f8557987ae118aabbc37106d2) (ReplayFast.packedGroup 6 0x45f49ba96cf857a094ab66d637166558beb1785948a4f4e6cb248526ad970b0435b56c99066528ab63c48907e95b162818de2ad870bcca3156c188621162b5fc33914650cbe1978326ad7b19fc5df4e239c4641c42019074ad77100471956b9806a5ade2cf84d3036a5adcb248594ad6f167cb4a8591086a06d489456b583661642862d0fb2d4e4312b59c7232d63597c382561b96ba0cd459a4303ac360c0aaaad55516c521864308b38ad5f0cb4b56c11b0e09436606580c90719431609883129c9b431472690d8ad571c9444956a9962e0cd458d5435a86a1812b53c2f705f200d2b2fc2fd2cbd5a2e03380d72d15115602884548a37146cb52c50f0e09597e17f8034ac6b11fc25a55c3857e094aa78c05f29e1555619a8b3aaaa312542eb541daaaa58d4b2f8d628cef19dc59e4a8d82760682531ca8d14c532e639284cf05fe1c12644cc89066a32e26b2cd651b3f2d9c32a8b5c9acb0cd459f8655166933be6cf95c31ac9313e0b6832695331c0c1944a6594ca507454c4a6594ca33bc19b8c4ea83b0cd4aa84ce78afa4dec2b94cb99972330466c854919cd32e6a0e854f0a9632e26cfcd291aee15246cf56a387260e54800555d94660ccc5a35365aaba4d923bec0610ef95a8602a83db02a20bcc1dc546f96da51bc518569fa8de286aae6cbc52b9a2d1ab4ec71f2d35044e08981150e095a6e17f8328ad330cd45b5865716b95a5ea928b7cad2b167c2c7568d82220752b1bc3372c6d19de33b8b6499cb12546724dc59b8a4e4ab45c06501aa0e34193566f89a61642aefc6812699361e3888d86a29b0ad41754ce58792152484f4ce3acde336a531ca6319b12a365468539151a154c52e4cd18d2e4532641cc830a86316a661ccc30a863392546ccd10a8e296a542ca8d15091546b46968b0aa214ec6864a6399c614ec5314a818a9e156c5404d57abbe33fc2a18d56ad2732d42a18cd0ad1f112c3a44a8dad1e2a3429b8a70ad231c84322568f8aa214ec6844a859aae2a142a28cfead1b356c54385451a055a2e53a8537151d37c67cf8df108123e6ab44c36f17e15a1e38787131b215a162d28748ab2b114c2f14d858e2a3612647d595191d2a6654c8c96ad071bf439a568187660fdab3fc7230c8959f639d873d1ae14fa634b93e928b9563e34a958ea40b4814363567b8b5a5182b18c80b1039544e2b88734814358c413081b72bde028401280e1085e16fca8956798b5213b2b3bc33912a959d636190f8ace71c8438295198bde546263fd5f10069315e63f854318ad48269048508aa371c84a8d567182ae0c9ab10c5ad0b25511ea23888697ff2ffcb10566f866a31f28bec72522f959b626693d684b30a6c12c566b81ee1afc15090f8a8730f743214c45a87221c25facbf5188959a609182310629593e38b964ea4bf01a492f5667877e0feab32c123213b14cc26b41d38792427c84e843b1dad01360e981d5009a0542b1fd63f0c054d969b28cf90a8229a2544ca891a0e14ec5365663819a1712b30c3c9187d597e2ab8d02acbb037425a565b8aa2315ab2cc4cd21f5595ea2d85d0acab1c444fc5653a7ce5172b28c4cd0e0958061ca91a4951314dc2a88a88a6cb14f42ab8a80a28f15249b29146aa8f15a439b553f8b5e56a2a2dc84d10f54b1e43288732a7d455616486c690a321444384261836e48842cf826118ce1d24b0081d528b6022c06580cd22aa4b1caa391d2ac9f1a5c91c564d8e761cf46d7564b8b3e4d52b24c4850869591e1e4914684c306dc2cf82610b255916b0393e72b7d590e2f4860698df1a1c63756418d0e182ab1fc057047d333e2a483c9092a13542208817105931a663486850cfa304a634cd2f0cfe301a5ebcccf18d22f5ab1ec01d00660f6ab1dcd4707923472b1cc6eb1a594f562f493d4981358e433e867f181158e669e8685183d57ce5c9865516e555e6af98c4d06d62f6aaaad5552c693f4e7e9867b0cfe3052052c5ab0d1a0294abc55558a9a154468a4d659aca1554682541dac72334a644d41d18ba32242a48c7aa83b58ecaaa941cac77315c2a78c72ac73155465a4189831205f2b1bc335143d58d65498a750a922a1ab00c0cf2c0158be24285c4a84f022c04880c501a6509ab16c4bf1a59568603180650351557eb17955f2b4258b2b19c657145d543eb17955f2c362a1ca878d5aac5f58d4b19962eac6b354c6b1854319f558ce29c854f1a0d58c6046802b2bdd58be68a85371afd58b66ad853d1a0558ae0ba8326ac5314fc62a46718bce1a54338562797960dac61f55f589d657d427856258cae194c6455623ac46291c2a08c54ac47155c29e8a4cac43313c1b58bdcac3f2ccc1b58b16ac3b2d0c32b8b3498d31a14634435b811a023c1ad561b8ab214fc2aa8a6a86070c0c2a3855b1a0d0c0e536854315110c061808303006958662f6822eac2f126c8714d49855e099a5fac36917e9309e1da84349823309c33e867f1821309e61386851a9930366a4867f0cf630aa5ffc36906de2ffa605cc0b0cfa19fc33d8c0ca3bb01748ee5615892a15542e853c18bce1a749e093f0a2ff45fc33f867b1851584e3308736a3fb16bc29f91fd297d584638786990ca24532b07c13b03ad58361c19540ac1717b42f49482ac13120425c56078d32194436256058c921914b01c48b07e5580606d81f922a9)) (q (ReplayFast.packedGroup 6 0x52c9c288ca92eb05ec46b86fb0e4a24842ac853f0a66272c8b288cc91af24840bd853300ca018c39289e70a8206a446d474d8a6624844f8854122ca236a0bdc98309ea05ec46b89790a261d342b9898702f6235c4bc898301b213d406a85c50a2625d4490806900ca018c80f820929a62a3446d498791ae25e44c18513208626ea3a6c0d909ea03542e28513141224844ba86fb00d2019c7d590bf209a275c3a688af109a5c4447f91652dca236a4c1c8d712f2144c4c1497991ae25e438f89838e4a279a4bcc8d7124213d4b99497592422674289871d12f1235e0bd897511ae24843928979931e16bc4d04975866a235c49087252e72257246bc17b00ce019446b83350e460c9c4af896b06ea229432a895891af019c0328723064e26644d08375114a19544c544c18212130428448c3866e59da45ac477042a477a3f1c337119905ee49089830e4a22d40bd853f0ab2272c3f288cc82f722d4483898302f61f8c3f2833711bd1f8e0bd88b5035a26a448389830e1a019c03287e5064e0dd41c19163066e22a446187e322b11f9606a806500c6008cb9d8383151a06f20bdc8b5035a036439280d50b8a26a4483892113061c3403280630fca1c8c0bd973b06ea0e0c8b188a90fc606848ac812312f24eac4ba417b8e4e01a4033806500c6008c00b81510aee41347de8e47217e3d6c0bd957511ad1f964f589db2e7612fc383870d06ea1c8c1c189f9130e1cfc17891590fca222c41b886b0e5a183c28348b58e4a260c39389a901b203542e286fb0b22166c2cf89cb116a008c00b81532e7b019403181a0ae77019c0328326916b008c00b8153116a15dc7ad515985e20d8c1a749a98e4a2474392890713061c9c37d892100ce019429f85af066e5cd4391832713f20dd41c189872b420bc41b185730b5a166c2c889a9035a45ec8ac834eaaeb186caba49838e4a24844c1896712ba144cb9cc5af12d547e6076820b23f201ba7d5c06900ce413485f874d115e4e7c4dd474d8e1a1d3430d8faaae6f100c851573591be16bc46649a9935216bc4df49838e4a24844c197338e3e52de50485af13cd260e06c80d50b8a24842898a0913ce26ec4c1904387c23eae39189f6930716bca5b85af071e01a403380651f56410c193833f06ea0e0c3ec875113061e148da88a9237249c43f1934aae63166c3a4572f8e4a5292b96c06700ca5cae38086f906595ca60d081410ae51d863b0872cae4f140c99056f78e465292adcc68f29ee18224f8c4f51396275c29a89f0ab6f0aeca039494ab4718fcae14ae3ab462b8aab5d5b92b6d4f2e15093caa16316b48584ad1aad62b42ac0c6912b014dae346936aa65b039c996551b8b32546a0dac59f0369544e34796f6995b1cec656539d8b364e72a6dc71f2a254ffe02f93fea38b01748e2532783be4c9a22ec05d29b5116e22e874708b55c9614f87810f9e51ea8efc61b23be522ab91c415007e01bab90c7b70ed201b4a4dc00504954c860bf949b081244bc442801100064c82b8fc0851bc55c762568434ae3701248b7571985b60b54070571780aa45140a6571580aa0f6a6efc56d1bbd577e32895deae2715b42ee5711840a174a914d2290db917966ab85bd2b810c1e44e882b09ae34b418383c70bca21f2ae0d5c119fe15546af48a5914a5172b87c297052a0b54136570d944a0cdc59c570b81b6037435957098116024423056bba9d638acb5d8e48ae0f05c429696c70a555c160b8832cad47597cb55499f82ca0cb246ec8dd133e0ccc4b440f986720cd446040ad81f202b298ec5eb07a2180a805d6a320d60e6c80548d58b3e4c72464c60b0c0a17ac1ed455b8ab615542ac88c88ab723542ad89aeae071c0437c832aa84b167ca124d858e1e3612b80c04103be025ab7fc63d0e095bf60fc838ca63b5a542ca931d03e60382b7dc7230c911aae3558292ad631c8c26496b0adf3094c19356f78bda08d430255c7ab8e09b2355c6ab04d95ae60eb81d502224f8aa12d4252d715bd62f68818ade7031c06c84b4ad9b13341e2565185f645f2b1bc7252ca1361e0c78d8685af0a5414b82d704d951beb1b946ead3f16bc9195637ad9a58dcb4f50c5847a4312b78c23f2ddf08748be4b6983ae07540988b68adc30bcc9eb427b84ae09eab49c361178d5986b4985390a9e32daa8dc5bd274540d6261951aa0670f846c94ec1acc23102656c73f0e7a32b2667c6850cfe3322449c72111252da6046803486bb0234047835c90331a1c5b44441892a333c22086ef10313ac604896e084f309e482a8ecd04ee40d213cceb104e209e47604eb19d6209d481956edacbe518ab75c47f0b8959be06280d105c506d60da966eadd30abc13454638996518a8e9d1d30b2508b61168434ac7f037cb1f56e7855e0992b72c20920595976064965cadc707bc0ba55f3abe6152cb71521b81b6486a969d47f25a558fe06682e2a55b010c95642218e020884b1f50f384ae43ca99fc02f267d5b861da8034a83b5074b7096e4adbb5b745a356e597225b8e2a78b76adc3152c2aa8b7297cb0dbc1b18be497bb0d941b18bdc96d300740198b68adbf0574004884ea16311c485856dd866e28cab6dc2b904d95b66335825aadaf13c4b6ac70306255b4e196832903ea05d2b2cd6c32d5659625f8c27117e155f6385957c9b0b063c6c256d182da) (q (ReplayFast.packedGroup 6 0x245a8e9c175065500864188021011600b40148019005605340a8859f16d13fd606980cf012202348e94fc38b424d5278ec091011e02347fa83491f9d3a0e045808f011a3a0c1a48e9a90b71bf438086428cbb00e432e971110b61db263bc67b14010d76047808d06ba31da782c64f081e53ea74bd1df126927eea188f04838b3a5c7e181c51e390d7606880cf06b927b64fd89e30b5e27b28efc64f28761cca501c68d284d26264c4825714053a660e28e989d1f3a3c8ef577f8116023c3478292aa5f1bf4a97543b8122023437d943b2efb16642ca435d86ba0e3296cc0c525b10d7617d835c841b070c1065383a3ca0f92485c08f011a4e0a472c92911ca095c485577b8996165a9b0c68d26c15de63468602aeef04bc0b38563034d53de2d383d329ee4daabbac73d0cfa219299dc03109a24cec94ed29d0b1d55fe34783d92afd5dce14a80ab81f602aabb8c5ed046a4daa328c7070ca23c22bb7c37310c95db63a386dcaed7159c2f14a1b8b9a0784107418d831a0c2c50d57698efe444c1495767836e319a1d2d71907495d96b06931aaec71d8c036576186ee2252bafc04503552b86585812915c15d762a78b74a32303dc8c843318e460cc2badc49727255d6632683190e095d5e2889126aeab044c01a575386520cb40fa96af28ca05d213dc36504f55d463479186ae9f1a3c11c94d6ae9b1a3c302574b8b4e0f4c27556a3ad4600d2ac7c6532b1d5d260f181db1bd948fe91f923a95fb131417d81bb15f94826261872502da14b23fdc4bf0e2e1d442d7853524110f2e3a38292815b0eb421487fb0795011602280aca6c7130c9b15747a86616842af805509d5455ea5984bf22ad5d160b681a6ae871c243858a4aae831b4ca98573f8d1a182ab9cc111022a1642b9ac5a909e13a1e0e381c11d0d5cce154824895331bec54c554d88ee5532b88c0e500e15bbe15d826cadcb11f41fc4fcb8e1221927b0c6170c363d82746ce8d038a07047504e8d9d1a071c7e551dfa3be398a783cf071cb15b8e0809677a1fa593e00f910e9e2f39a478b81c31e59477e79381c31e213c7e23b91de9e0f3c1c0e18f1eac0f398472c8e6308ee08548efc3ab07fe477a4d9c9b9136626f4b0889c08f4719ac4da42118f460842ad7c03d00dd55d616086b2aa3b1e9c3e64df7830206440ca8df684cb501c13254d3881a103c7ae54b7844a18b41294c278892309a91fd23f059952b63a48453259e040c25b532f8192037425b4c2788f6309a954cd252c9e34a294ec1f303794a260c58ef3295949f618f839ea4ef11b423b8edaa3230a848c893caa4a703fc1d3519383ba464a902c1dd0302464e93b815aa2b3021c14d82712325454614d82d2a17f08541255043820201fa529c049047e1a3c3014a4d949e29342d78a52a05b040425c877f096611ec230501f81ea4aa27dec1172dc53eae24183bb07f53d6e179805306253ca69a183e51dfb003400982449dd7512ca0886089c8f1a0c33f86a29bf30ed4b244a8d88f211b42e846a788f21a9a4f8c16d035127ae324965f22f9128e23384a29397093c11f49a9ad4e00d409683128c9317bc1f78648934312fc29c958d09ad267617996ef2da126660a39172931f08c497047578eae187a183c4bf060d262e26484ea930f0e1c1cf498390aa22b24bcc4972c0d25d634b870f07460dd49d088ad0ebe4812337d5af0cdd257602b8eb092ab2de45bd869516f923de3408b888ffb03dc3fe48f380b6494a472c08f01160a3c48248df847e45ac8a848d78202018c0fc927c919b023c15b80e0919711bc1d783e29117078c0ae47e583d64a7204cc099265e05e23a6c1010bb258d2272c59b2a3905f60778070807724740be803b02f6248449c85af0a6601a40338065064e5cb41ba8751114a22ac327888b0c9224948bd891482fb2474490874d007605f40bb85130af505f601d80d901aa17140bd892101ae019c032817d1196048c466851314120c9c19683750e060bec9d5838d13ae1f942728590919b1d3449048cbae7a05f23a6c5af127105f646689208077036406a85c502f6248403280630e9a069c01d88cb02fa233646d97350a2505f62a0817c91971cd44f3403b80ca018c0d3803b119a15640be403b80ca018c0d3806900ce14fc0be88df2e6a37e485f904d1f7a3bf4aba803a8e9b1d344f5896b01b203542e2892100ca235c6fc88cb2b42237a46bc9212b425cd419b917114111d3601180170e9a56840a848cb8a8206147de47e385520dea3a6c92101b203542e28023002e13142cd859111ae144c3f18df90e9a259c29f88cb029623943f2928912a9232e0328fbd22ca23dc45f474d9bf2144c262892100ca232c47988ff0e9a45947de88db11ef05fc81648f38046005c0df95a10295232e6fc806500c6008c00b853f11e606fc46548f380ce413403490bf2aea13142cd859101aa019401188f322ca06f49b988f691e701947de8023002e052c0e6902d1dd605fc0ee8039066a3ca23f1c513098a25744f3897511e645943f14975898a25742cd85910046005c0df89750295235e26280d901aa17142cd8591124205ec01180170b5e257446b81bf029615bc4f38975866a1f944c748d7898a16bc47991652e6a0cdc39a94b682f71c7c0bd48cb8352052a0bdc975124205ec46b85590a9614cc01180172b42) (ReplayFast.packedGroup 6 0x283c40243798d7e0a8407b8a3b059e0dac308840708d20184006885707d220148f288591086207c8f5865b0d4a391c25383790b66225242bc00d0d7e0a8407b8a3b059e0dac308840708d201846da8857103e219c8f584a70d4a391c2d8871706f2469242bc6bf0c22101c42b86589477184420382a10d7e03dc23487cb0f8e1f448f28809104a4f441f486a50ffa129c1d483af0b5e10dc73296491cd528d6402876b23924f42507c8590cb127d616989ef873639524f2d1851cc1278628a89d388fe27462ec85c48f93086c3e4948b1cc51f2610d82ab23aa395c138824b0c1a4e6c732866b04b6471c3e491b71ca921a6156846d07e60fd427a85250a3218347358e690e9607b435293f5108221a24e4c0210d761af47338e5d056622324e1c61b075611dc1f549b3a30a1a3ca68409f813e075a4d1c13b02a9266e276916502a9265e4cb8e2b0812427a4cbc3fd080638fa4c8c31122e6014c0a6496d92da264419b833319992646620833918d9263e4bb836506d630b24c6cb9b06ee2d3a28bc5170a1a1c12291c51d0a464602468c8d11c1606147b948d1832e23424c4c0ed23ed260666c8b01025631324bed65f26e904a64be8981157e04a455a4981824a049c5e7497d9476283c0958a3492f7167cb5a497786d20dbc1b18bde92e716ac22c496d94fe292419a8a58887b25b47aa843d1ccd25b621f84391cc925960789487094525860bf8160903308a440c495787564f424a9c39516cd254624595a30c7e00cc1fd494f83ba13ec0b0494b88d2173c20284a69293007c1fa4947821247124a2c16d0ae5250e23c884e928310e4251866b103a202c214493f80aa054a251c439094524165b38335167d23a6a0b94110529239e1b695728413200422e801107c5081610288e70412080455048e796ca07fc55542059452287c1028a0c91c33fd407047f5823a06f22eacef32512527222fc40907fa38ba221c413216d0e7619a8908850b130cad6427da9f6254c1b2893e83971acca93402190620a14a278285121643d422f80211d2e1c1c4a688e704fa24140e582c50886251c58f89431282238c470886512961fd42a582052ae60e74741843b1e39110e010828508be253413e890503960b1448590f51d2e1c1c44087c5128a175404a84428bab242c47485d511f5251648589c512e617564c7827a8887242c74b90f50e0e22043e2898f04fd09f609c944c8397239c22f894d050a242c87a8e97012202342ea827d11c2072c47485990886240a470c091011a25042cc89510887164c1bb943684fb1c1c06880cf012202344c6951b0b320e344d189910b26165444e870f097e14e42d686fb0e0620dc28481570655072e4ab85d511ce117c4a68285121643d474b870701a2033c048808d0c9e2194440889911521f1440b879d0b320e342c985950b5a1c0c13e80950396262444a94bf06ee1a4c4c084430dc5072e045808f1d723adc1cb81ca84fb25ccbb089c8839709f4b3481ca8bab238422f894d050a242c87a8e970e0e239c43288490116023c4a285d51386265c4f7897d012a095c75b839b1d351756142845f12ae239c485894d1d2e193c2ea82051225175687a85d4928b3a5c4a38b1f1286252c2a582052aa225122eac5d509224e522eac70710ca2124048808d0baa4f7c2d6977b11d5239e1d38285004245dc48292e1046245cc091845f129a242c87a8e97058a25944b68961128e239c4a7894892db242c4bb88e7129e25ea4b2c9d311ce253c4f249619d2e1c1c879495788be0a14a278c0b121643d40108e9722e64b848bb812311ce247c482891b129f1c1c25f853926bd24164858f1311d20d9447148e785e6132c9ea899c88bf0a14473808d012216742c985ad0116513c346894f08be12444824285811600a400c808d050a20c4a118152920b023404885950dfe1bec8d88e970e4e034c068802d0c9e0fcc35986431366195432b89f491d723ac29c854b13c123ae4e6853f13a1239e2ce942f1fe90d6e24c85d6850b022c04681d11d2e259414288e712c23a2474886690cd625b439e87070e1e23ac4ab87e7127e0dcc12b886512a622a4ad9835a91d71c1c1b691ef1e2d0a164758285011602340e887e7011e4ef448288e8850b23ac3f3868710623a5c383864f1d123a441b8978112521cf43348899113a20bc3ea899b02564e2414284d69337023c4a38257277a25da475c08b011a07444188e97287623ac4cd898d1d123a441b8812b0cd219ac78d872b13361cf4418898d1d2e1c1c8ef8f212bc1477e06980d10d6d3c5e387874f06ea0ddc1ad895293ab12fc29c84d692cb20c4045808d03a2034c06891df12ca27f447e89d51d123c5c7484fcf82563c6a790c3c727113c5e335812b0d663c6a482c08b011a074447089051e4224a2010c021284d230634697088043022c04688c100420742460d42d1d2e008478b88e71d1223044ab87e7127e5c444a9825712c1230619c88c09e2f00848b94f1392160dcc1b3944f12813a9674a8f169d230244045808d1d4a3c4c7e781c71d213c4e048808b011a3a9478957818e563a5ab84c5a707a65c228efd1df1d2d50b6a168e96ae23023463354fb86c60dbc4a0543b866a3a5aa18c72728dd50b619b88bc918b08fc63740f981f2231419b8956929b50b44a68b1ea84f3a5c49891df8cae))))) (q (q (q (ReplayFast.packedGroup 6 0x94a92ec0e301fe373c72a97a51cb2032c92e8e632f52094a92ece5501fe373c0bf81dd010e016c0818e6701c6033406484092642140cad784f51cd61d8c3b68767109e2094b8882a71cbe39bc94d86b924ba1712bd4c033019a0fd2bd3c46708d211ac7328e631cd6148c7d557a583ba0a8c92257a38f0a0c7c72897a1830a0582bcfc5251cd5442e235910aaac3162418c8321077e1c1431c96c68ef3162403481f909124f7407187791cba03fc6e795612f3b491472c5561a82e1c8c18c86390e091de674d8355091207e49ee82b90ef239a428883f3006609b23bcc05d06aa060c3bc81bf2ac15e6e2088b70af3313d415595212f2f476ca968e56af2b003c12556df903e206c8e696deaf2718cc9e783f4af23183430b86b50da639b2bc7c06301fe0382bc6c409081a399c2ec8e68af17213c0058242a3f3021405c80011ca60dec8fc978986865e1e0df81bcaf0b038c91e55b380d606844e8816d02ee040c73380e3019a5e0c95a8e63075e495c2049279100e39b43b695af2b655e0e0818e6701c63984b9187630fee109abc0c1df053e213abbdc17701c648ecad95279881e0f9493c923c9aa30c7c72f82bf063a0c944e8816502d201940bb8091090e03840718e552ec2396c1128585292a18dc6a85761872a077c04382a5018646ac3f781bf25260dec72983430379161615f82252a6252542c28266ae23021c15291ea93a357b40d595ed1b9e02dc060846502da05dc4e88e6708d2119c2368e631cca39bc95a8fab1cc2183431f97231cb21d8c8da824893a357b46e780b7018211940b6816902ee4684731847513a239aa8d0d2b52dca0fcc730860d0e460efc01f831d23423962af6c19d2bd949be14e82a31cba49bc72d56b589022742af6c16d2d6a399caf68e5f06360c8cb848e6308ee3c4c1608e6eae130efc87e56b582da11a42338e632cd3449c73255edabda04040d555ed835639540b6816900ca11941ca96771cc611bc23a84771cca39ac737809101c20afc15d8e591cb61ed444a5551877643f29ecc3b927b15276033923b00da395c01b821d007e00d41dc8e60a48f0184233808901ea52741fe84052a0639847348e6b26223974a5b9573109e1dec3d087c710165544a73849b248d56ce2ff8e56aae707640ee81db1ca2394c0ce8515022e05d2a4ec0f500c2119c04480632ae63974a5b949d103e47ac0ef81e103ba076c72f8e6b1ca2394c08b95b312965746734819d244d56ce04686b90d7e39bc98b9122ab5b0c7c72c557389221094988845b27d62dc2a8dc1f702e9527623383af23ca0f9430680f500c20224a5b951b1cd607842e6884f103644d4a4e86b90d7e032c06686b51cdd546ea5b8467075e47941f2860d23f6018ca8d81df03ba076c72f8e511ca6023418f8e590c3654b412192711cde395c1098e5b2536448c02488df06aa4d4c86c551ba96e0184044846701ea213c3e382c5075e47941f2860d073646445ae82d31cde546c1cf5551a90a109c730551b8d724a6aa81c089080e39b41fe8e6126223974a5b8e5501ea11a403081e1109e540aa5bc29905360a741508e5b1cb252dc73755039caa17340f083fd1cc24c4472e804b01ea1e84a73807ca9f70a74234806101ee033424684871cd639940448e5503c2173442791eb0f42206c8f2949d07fa39844ee94e782ee538e1cd820ea93b11a425088cb27d6140c27b89dd290f3944a26c19d1cd150ee72e80f705421afca0b82cf286f09c472d427384e6129aa16c21d1cae49eca13c01d006608a41139427044a08c4066810101fe397414782251cb609c47348e671caa173c01983f30a46178459254278a2e0fcc066910ea847448ca814f1388ea3c4c73552f5a91e2792944d3011cb9481e9309606902703c403845b181ee1b0c25345858b0a538a139c40908ee21fc92b83e904e639942d888131cd5215e3088e610802215c9e8458d9caa16340ee818127b6056a8fbc1811ca947be1d6930f1cc147261c7839b1cba472472991df810a46f28e4c2b32362396c1aa95d0a363021ca7349e183b207840ee8e6b13c239428cac19122cb09248de91b500025d8a89ccf5523b6399a879c01329153d56155861b1caa0e6c9e5913704913c8607b82ab1e3b1024aa64e8981e607847444f1b84e221e278bc47f00c6040416091230042481c7364f1388de11a47328e670122235a779c4491cc13ae60798e549d233a4472d87b10f761fcc351866b1d37162c7324e91891207e403182b927ba0d542c48e5503ba394498d85830646027c13240b381661af4309829d1caa3a441244e97867248f2748d1fb0f96491a744c6bd0c263a2404380850016396c729913906aa0ae413782689d130a7402f824521f2084c10d826f2bda396a741c4370869391e33a858b1c1739ac666c1e11ca930b6733860d053a2d3c934846908d6398c7358e55110639442929126969f000400592f494b3022423392689477465472847b99ca24f943dc48958b16394a409c58b0ceb394c222c1db1ca909ce1d58e61001a0de473682a10d7e03dc23480610f061e0492a87f30f8209cc351860d0c3639642ff8e5727a60ec6a0b8e5a84e70ebc1d583b10026003407b846900c236d46db867d088a204c40b885d110219d413991c306c209621bcca3b2796184420386bf08d20de4433c3e510af) (ReplayFast.packedGroup 6 0xb9a0fdca1b03f6398c23b8de283f7055c0d681fb010a286c06e8dcf1e2600cc10e85231cae0fec3209189230211cc2c38e649e27042c50d8dcf1bc611b42398e671cca3c4c4e951c98d7a0b4a789c3bb03b2037406a80211b9e5054730805722123ac4b2f86392d560fca6f1c10b010a36660ec91c49437373c05a82a7055a0a8472d8e5f1cba07d40f88e551ca2394c0bf886b13a7395c01e924c90d70e2c9f647efa56a39822d9c05b0556184c122884f000a5d8a059c069004203849ee82bd0566396c72c8e5d010e086c6cc80ef01665262078c2ab08ca122423e84830d4a39ac7338e65084203c452c85b3094d085e8878dce804b089472d821d1cae00ac01287ef0c7e085ca118e628fdf089472d821d1cae13d4019802b004a1fbc731850309f639ac734912303f24974b5a810490cf089472d821d1cae13d4019802b004a0a9c737879f224639ac2818e630c7e1fbe24583fa8f3f0a9c737829b1cba085c92e46c180421b0472f879f1cb6030405a82990c9e040c930888d090211ec7318e6f1cca18441d787ef1b9e215e18f8e51030a49e23f7c2250c291b0614f82ad0d811e7e14d82a70d83397473781030902498232cc40f0c2e54e230ac0ff0562094c88780490096590a307c0492c850e6618f8399250e399a1ccd3111cc20c9418e944b0e0a395418f8e5f072a5e9407a860f0c660e641fe8e628c1f0ac4941825287331834319862d1cc639bc030846907560ab41f2880323ca1fbc8f5837f010a1d2c72985891cd5086601e842110261dac42c82191cde1aec3088658843300f421088130eda20943b191b3090e12347328e6b24ae232c27e86150c1e0864174d1351ca90866066803d0842204c3b487a70eca1ebc1588db51b6e1ae43608e550f360e3c1cc82e910fa09bc10c82328f3703c40c88a1a8f3339841d588568b1b0c2472f8469021a396415e860d279a18340868e591caa03d40ee806101fe39741cd91590761043672a80f50302018c2c6860d0c36185c7378e6d248e39943cc80ff1cba0a741cd952d021a1eda3ccc48701220b0489180e11cd607c42818e53010a49646f18e5b053a5d0472e458d842a395407a818103ba018c12387b7225e04340b0815b23920e6c28193db05563974735808d1cde03fc89145058612397c72a818103ba141472c858d0f6e44bc0b0815b09ea140c4e993da8b1b0854a45952d048e39bc14c829d09025e4472e45059caa060427fc2bd020239540ee92d9230a443c46b8e61003a39ac1d582530a061834a80816086fb512c19083190e0a4c4473083ab057a3c4c72a924707fa39941f28803225e1632184d2f31cce018472a81dd030211a407a95af1cb20e541ba810d09fe1e348e687f10fbe1e94b88833f0676083c1058e5b0612173411282b706fa06b4a4a437d83921e6487487e126960dec1be82ad297d13fe72a81dd00c205840ad850300124f6c73580c3011a07cc14f82ad1cba39bc07f928a821b395407a8469030207746da8db7225e1e9c3ee816102b646e4105833b0a06141427f8011021a4f6c1b88e6b0b160724732879b0f3e491c43587451cda183c360840710cd56be10a82a90486565e3db91fb225e50de8f5800902b54bce72a818103ba279472c82150552090c97987b71ca644bc0b084f50a06274e73581f313a527964f28e55072a0dd41188157078e5c0cacb92871cba0e7c304868f1636453ca1b5597878e08c430354cda3aa395a880d64f22014abe9578160a8f34e6c7325405883649d61fa83b31cc1366601086170c26398c93a8e6e90d33bcc25b40f79cde1afc23680f70c1a0a6406f84f510d2394402e81e9222a396415b8e5b280a210c35186a50cd61d2c7328e6b0a22366288ac1e900ba41248f591f523f65e52824c00900164122434c3ef10d142fe043821b29313c6e8ea8dce9b330fbc2f28e6f09ea149472896490c1a162c7298d991cba16047348087053210dc78d968f1ccd366614c82b11cb2086c6cc4f1b83c6017435f80f70e6212942ab971e9b33092c3c594788e631afcacb45e59cde032c236847708f211cc7338e631cd639942888e690a225764a6685bd222a1cc4677869f0bca34846cc85491add088e72881eb1cd6078c729860d09ea086c73490bf1cbe0acc72e82c11cde1c8406f80d701a214b41f7858b1cca19ac78d8e57044600d408e912d016639b285fc299019607a412587b7225e05840c3817700ee373a12ac60d1cd20a6402580571b9e395c9f280f1083e56bc3b191b504aa396c15b90bf1cb1095672b860d04aa51cc72c82b11cba5eb6147827116395eae35c86bf0972399abd2c1dd2f550b3ebd48e50842f021c31f8e6300c218b473680e3019a032406580c5042e373c080978f1cce395472e84690d860a6c13890f9059e07843e88e6b104a55cc4a58e68842f085c31f8e630c5a39b4071803d081e01c43b187652f4a1ebc72e827104655e960818e672f4a11a42368e630c7e39babd2ce550206399c07187852366183404397a51cc621fc00897ad017a0a9472f831f1ca205fc0ad56ad82325ab2bd6c05b2312213cbd5ce5103be5ea618f8e5eaf4b040c733803d0c6639b421088130c1a1d8c3b591b510b251cc72c863f0c6639bc73684210d761962a39c21728e5497607f8dcf1caa040c73380e301965e9472c925d2f4e)) (q (ReplayFast.packedGroup 6 0x395407689431cc6274c7298085004a396402f81d90ed248ec72b864b0185274e23c84711cde274c732464b804a396406d82a3053a192a4a1c88b1cbe07c472980851caa03b40fc8e6b03ea39449ed84f9037239b40128e5903b2036c23a850329fe53c4b62912f1cba0a8c3b48e5b247618d472b488b837239b40128e5903b2037406482a9111639440f781f71ca639ac72a808501da4a1c4a18e5d0db60e5482b87a1041e171c25c5057804a396402f81d927f2213c732847908ea39bc73189d38776545a4a1d2871116394472a80ed03de394c04281f71cd606e473681d901ba03241cb89d3041e171c25c80251cb20aa402f81d90d721b444538e6f12861f1a4e9d2871116394472a80ed03de394c04281f71cd6009472c82a900be07643d087a7109e5c8423a860d20ae398a445c0251cb20aa40ec8e5501da4912325ce5b1cba18d6140922c837306e42d9c0ed1ca906e68c480251cb207640dc8e630c2e103c79482a91cbe13e44e9850da34648f20dcd287037113e60fa928a837306e47328089004a39643258e6b2312076406e80d5019e16cc73784f91cd2222c91a923b00da398472b8037000a4ad41d991090e42143430686350e0a0914a4c8301054639749f68e5a911702240128e590ec61d9c3c293f71cbe07d40f88e512372394a27cc0251cb2192c7358423247a1d8c3b3878527ee397c0fa81f11ca2394c27c93db111506e61dd80251cb2192c06e80db2736449c899860d236e398401f841b00e21d8c8da87b11cb64ff426581b92393501c13651b7889257628c4c0dd019202dc3258e6b08ea11c47318e650776462420d8e6108925974b8e84b6a31302dc3258e6b08ea398c8c4876308e239941dd923d00e24bcc01b803f1cc2449c22492632cb9192e0128e5903b207dc0fc8e510c96397a8c4d1b50182009472c91890c1a09228c4c785016e009472c81d92312397c82b8e6b03ee3944325c64b1ca946260fa81f103f2395472893db1cd6221423884f51f56399282bc47128f1286e35c84b893a707640fa81f103f239449ed94fd1cd521ae14d8271236d183e15091c889ff39848848e6282df07d40f88e5514363942077c0ef07260a7c91f837b04de09c472d834320ad0096012816f1b9e05a40fdc0c900fd05be72a819102de3954076806d0ed21e9c3ee80251caa07dc73581f51cbe07640b98169144e0e5419f833b041e0c142d796dc82df009406d80d5019e00f401f8e571cc208741298723063a05bc9ec4025804a03240fd92ff09fd07ee0fd8e6310d6183a0fdce6d1caa07ec7378e5103b250b430a8e5d01e60a8435e818123120e6c0b082d30f9e1e32307c4ff1caa07ec7378e5103b211dc30786151cba03cc15091891e25183e064927a89ff07ec7378e510192036c3078e6309fe18349e6460f81b650b40c3c63304a5009672881d901b6373c9438e5501da009473489d3030e44bc3b4923d00da108c206803d1cda398ca408e5683f707ec435860e9bc706146e7486ba3ee39420fdc0c9003a443c72a8dcf1ca205fc01292371cd100966e780ed02fe21ac737860f043a089472b8e5b007a01b43b1876b0f0a1f3c0128e5f03f64a3ca11402583b207c401293db02b921ae6e7817f01da076494192590002000c01e91c51cae0a841538de31cba21ac72d525982fe03b40ec925900da0024a095259a50e016c0ec80ed249a463c72982ad03e2397a4e9cdcf01b639a497984f909f639ac73181f324b2394c72a8e6d01da52044e95501807a395a8c4c15701924624a5fc1a500fd462627a80c9139e398c2818e6b03f2397c4f2c3092999273e06e80c9139e443a3efc78f100e0fa227fc47701924c3c7308e550fbe399c8ed8e5709fe279472f47df88ee0eac07a83fd23120f9472f880303e207e489793db0fca39aa307c0db04a618b473695a31cc61a4c06487df0c1e373c2078a20a92b44c40b0525983ee07e472881fb1ca9183e03b94850c1d1f7e73681d902d2394492c85031cd607e40f98e5f1ca639548dc81fb0f1a473430a87f10f9e1f7c3d28e5d01e60e6c14f88a7067e539c1bf86c323f9496606d81691ca239b4129860d03b205843c7912f100e1da492c8dcf081e01cc00383e6a4b339b406486151caa39744c3839b261e2d742008e60a46f373c0ec821d1cae00f491b8e5f03ea07c40fc8e551ca24f6c73580ed09f201b48d1815ca46f39541128e5b054a0dd46e7821d010e395c01e805b03b203b4036918f0ed61f3c9478e5d246e49647358e6d03ee07ec728523788ea48dc73154239cda496472e5415832a3952979ce6903263952945c1851ca14a1e0c88e54a50711dc23c84731cc639acbab8e64a4f3140c1f4525981ba036c36992318c5a1ac28c4c1d9055a11dc78985031cd607cc72993db010a4712789c45d239e021c0068e5b07d61834a0b4de383f639b46e780ed01b65204a018e630c1a18b4737847726461df62ff8e6083f707ec7378dcf01da07643be8e57007a49340368e530ec607cc3c28e6b12c213d428189511cc51df60fd8e6f1b9e03b472f8de31cc6103c3be923d1cd61d8c0f987851437478c72941fb9b9e03b40fd8e5303e6286c72f8e6b0e9603b40ec91d70fe248c26f1c21d2b451df607681d90192036c207850308ea1df499082ad053e0a947338e6f1cba396c36a85878502) (q (ReplayFast.packedGroup 6 0x1f2c43582d31cb65eac9ee85c71cbe077c107416f858a476c72b810108fe05ac7318e5500c6009473083ff02de399404880e1073607bc7379607057a07ce1cf8b5c83df39541cd82c51cae3c5c15d839f1cb60a3c5f841b988ba0f8a0b7c16b1cc639841ff94b71caa03cc16291db1cae040423f8063004a05bc46697ad1cb505be731846f0112018472a8e592c0e39bc78b8e5f03be4664a8f416b82d6007c1d983bb037239b40f8810121fe05bc0f781a483e3007c03d8e5d1caa03cc1dd8e6501120ecc7308e67087a119c0f88e690b9e1044250881d1016109a0f8d4b71caa03cc9e495730c5618cc7378e590d7e017c92541b982d60eec1d98e610372399c22d843d08262dc20dcc101037239440f7c5252ced06e60b583b3077605bc080801f00ee055c0d2416f8bb21d3488286890b3a11820b5c4891caa5b1c1f984f50a2214947348e5102d6396431f86331cde39b401081d902de06e4733416f88da05ba0ecc02505320a840ec41b9820246148ea964282df077402e81fb0b9e1aec20e96df094d05aeb638e5502d6399c0dc81ef1cda18ac73782ab02dd07be0dc816b1cce122472a8025004205bc14c829d03b35e3c72e416fad8e183424483f309ea149472881dd02de397c0fd91b12e3e396c3bc8e528373395424483f30a4a39440ee84f52d8e183406092ae82df5484b99416b9caa12241f985251ca2077427a96c70c1a018c012810101aa39bca8b8e6d004203840b082bb0f1a396c086d19f0f61035672a8e5103ba5e62012c1d9004a396406a8e6703f605ac72a81ef1cd607dc0fc81f31ca2397c72993db0552021408691c5092605ba086c1ef1cd607dc72881b91b9e39540868e6301ba03240bb818300ee39a400f92a283df06e46e780d51cce07ec0868e63004a39640ec80dd019211ac0f7817723e601dc72b801f07ea18343be9507251107be06a8e671caa173423581fb004a396402f81d903e239440fa81ef1cbe394c154808501861e9c1ca820e83e30354733846b0372373c72a81fb021a398c0128e5901ba091c0f88e5f0552250c30683f9273613d47328089239d091e0128e590372373c328829d1cba444c72b82151ca603547338e550b9a11ac0868e6303b203748dc878d0f1e467c42282470c1a0fe427a85b48ca3394c04293db01aa399c23581fb1b3106e60b580d51cce07ec0868e63004a396406e841f082a10847348e611cda441c95a92a50c1a18ac27a85191cd639bc72889d3250e0aac88a971f1cbe07c4729416b81aa399c0b584671cca11ac735810d1cc606e4bab8e6883730354733816b08d639ac0fc8e5f03ee394472a81f327b607ec2e7818302df0e548c9416b81aa399c0fd816b1caa05bc6e781b91cbe07d4728818103f239ac2e681f127b6394c0128e592372464c3c6839b233e39748898e57042a091a0dcc0d51cce07ec0b5816f1b9e1df472a810d1cc6009472c805f03b2037406482a901861e9c4a18e5103ee39ac2e68395041e05dc328851903720fca4a1c0251cb2035473381fb05520434731911509ea273a3bec0d51cce07ec0868e63004a396406e8089010a02e47328e53077607bc0f88e511cbe445427a83f282df395406a8e6703f605bc04280010012394c0f781f11ca2397c0bf9537261505be06a8e6703f605ac0128e5903b205bc934450d8efa395a27cc5191ca107ee07a8e5482d718340fd8dcf1caa043473180251cb2037406483f507f24e6c00f83bd09ea399403b808902ee05ac72893ff1cbe07c40fc859683f718340868e6303b203740fd83f527360ecc7328e61011200fc47941fb804a39640b7c2a91cbe13e4286816e821b009472c810d1ca207d472f82a901aa399c72a80f503f6373c2048469292e186c73780d51cce04347288e5501ea07bc729808503b2009472c805f03ea397c15481f71cd607ec6e7840922161ae406e80db107b183435a41fb821a394441e819d03f520f606a8e67021a394472a81f71cd6173473485e10ca2101427b8a6d02d6341a328d4151cd1043606a8e6708d2009472c81d91caa03d408685031cd607e40f98e5f1ca64f6c1548085238a05dc0bf81fb1b9d043606a8e671caa03d423486511cbe07c4729810d03025c7a086c0251cb20a7472e86511cbe03547338e5508d203d49908dcf004a3964889810d1cad194606a8e671caa11a407a93211b9e194473480c913c9194672a84fb01aa399c2028469004a396402f81d91b6e03d42e7818311161e3c8e68807104a20f43d283e307d25004250894b0aba407c107800d0d020db48f5829d0ca1222e0c1894e8c97444c72b41b9803e01da06ac64b0372373c064918523aa59040dc8dcf0192443c00f801b23aa192c06a80cf26c24cba325ce55004a39644458e5d053a03cc325488b81ba032406d86db05ce12e4877932e8c9706e46e791db1cae39540128e590c96060472881f503de07dc4458e5f1ca639ac8fd808513a64fda325d1891cd6274c4a180850012394c0f78e5120ae192a8c4d18903ee39428c4c1f31ca607e472f80251cb2486482bc78b20ad274e23a89d31cc5415e0128e5903725e5c6e749438372373c8ed8e57004a396402f81d90f02467c445c0252a5a3962325c1d902b506e64458e5f03ea07c427c8e511ca606e489791b8837306e4736888b1cbe07e473584f903e2) (ReplayFast.packedGroup 6 0x11dc7358e671cc644fc87e42a586b209b2114c1171ca6021408d8119002a0c7c72f81e520ae398c0308229017239bc152956508ee396c1a490f90f021fc494983951ca943e6ab28e5b004600a401280e303f60384733847b1cca19ac5aa50578232046c1928705005e18e412946418c7219043824bf1868609b2180d1f702b508a60178252802b00541148e6f054e396cab282ad1cbe0d5401880290046006c180831f0243134c090479797e2058a114c10704521204245848d090e399c7318e6b1cca1e4c3cb8e510a061f945f8d13111951e5e00a811702360c9418f8e5f2b6e2fc23c9c4092a06373a152c2ff022e0c7c1ac4267a6663942114c015018202d414c80310036008c014802f004a08a41368e5b05360a9472e8e5f2f1e373c72a82530c1a18b431b863f1cda398cb59831f10ae064408f8e51000e4934729422980520a6401180150062006c18084d30d6e02e631b96fe802b0a640118029005e009472c82ab053a0a8c7378e5d1cb6005413392650d65005672c82a31cb60a64017826d055639bc2438e650916398c1d7848d1cd6008c1138e670546396c14e8e5d0552397c05d80b9020e00c400d802906860c041aa8e532a961e4c3cb8811084e3984a748e57042a005401e93111b9d089e1558e6f004a12049374217a0ae148c73582270452145c7348225006600741fa8e6f1cb603342418e650cd6085c877c5c9083e4c24688505780660fda078c6130556092c3dd88250fe603c27b0c1dd1ca93c7e17e95e72be13c5e02e805f2b5a39426ccc46d08ee11cc7338e631cca02444464bf1854a396a008c1e90ece01740fd97111cb61d8c8d980090022213c154829f1cb239745f88dcf282e183431f887f1cc52fc611294170c5a18521d8c1e900ba07ec0bf89e514361d8c3b391b30f0a25840ad84f5001200444e78e6f12a2398c234887f2e2218341d84a1b83f65c8c73083b900de1024210841f1cc639b4734944b0c66145c1fb49e583d201740fd8001000e000c01e815b1cae1e3c8e69411100e183443f8e630c7e39bc4e7c46d055a47aa4d9c05f03f649c48fd971112a7077c72a4635855e18d24a7c48b004a0ad4bc7801900f5250e72c82151cc6522c3dd91fb233e201c4a1894f1cd613dc2819486929f3964731821529161edc89791fb08ee0aac0bb805f1caa05bc73381fb129e39a40ce9573286e39424a7c1fb1cb2398c10a948b0f76209472a960712961afc9888e5c928711dc155861b02ee017c72a89c307d60fa4730800d0096250c735816f1cce07ec20287812ae639a24a1ce5503c24b9c8f545059caa040c03f817702de39ac0f0802500c64b6445a8e6f08f2443c00f93111cc2476c72b86db0c1a141472c82150556250c731888d08fa44141f982b30b8e13d41258e5f0f6e1d2c978494382ee05bc7358f1f291639a43dd819d100e394428189c28a0b0094031810325b222d4737807f02ee05bc7358479221e007c8ed8e570db64f0c318979313660e6473187350a0a394245ac2b524052116b888e5a903b03b40c9806e8fff1eec8da88070ec60f9400380728ca3333420481fb08ee01841538087109e1d8c3ff881d0c363964a088650903b021c153847703f649ca3ffc06103f61e0c403884f0ec61024012860d10fe49e41f480071ca213d4037817702ea1efe17f811b27a91df60fd80612622395473081e107fa47a23a6c38f03f639540f091a90f35096e15882e7090a096c73292570ffe202c3a688a11cb51de62c497588e9b12147329257100e1db420481fb0502194672b803d00e116d615396d884b707ec012860d048e373c20485b51cb20ac4a08941728d2094c1738e571cb61234242821304de00f47378e65054e19ac12d92970f7d16d6306861b1cde12342974247804a395496c92471cca1214930978f1cb20ad412341ef9caa491c7328485012200940f78e5d01fe49843698e59048f186c73741efa96e1ae472a95730c1a11a40fd806103de395c8ea80cb28060e6c72c82d30f961f1c8fd978a83df52dc35c860d1caa491c732846903f6018403181ef0816396ca3f8e6f0c36505c72c41ef890a024423481fb00c2009407081ef1cb2186c73791230576397c72d839722b107be01288cd057e396c737808704e259aa0b7c16b1cc6395423f810102de39a4ab985d90972091c72a86db1cba03cc3688e6f054211dc8ed8e570d7204040308063004a07bc72c88cd1cb6102e043827121f107be36d8e5d0da239bc15091db1cae04040f7424788fe04040b78e690bb212e40b58e631caa018c0128e6d004203841238e6f0c22102c72e926125860b6432389531cbd102e736824708fe04040b78e690bb212e43a68689058a1b7a123c06308fe0404012802101c205bc73485d91caa55cc0b58e63057e0aec72c8e5b0b8a185c3d884f50a2a5484728416f820211fc0b58e631caa018c012816f1cda008420580e1048e397407985b51e2e0afc15d8e5f1cb2396c0ef83970c2e1ec43db91fb0f4e1f2c10791510b8e286a2dace5d1cda398c73786bd230a1e62123c06308fe04040128e6d004203847319261056a39647b0864716f105be080847f02d6398c031802523b6395c0b78e5d26224b6473080e124c20eac1ff82b51cb222d4737416fa30a05ba0f7ce55073608540798063004a522c3db91fb0f4e)))) (q (q (ReplayFast.packedGroup 6 0x186675c80b31ca207ac08d8e630a0600542dbc61b088916060908e530236398c0598e51020e0d0c1aa8e5f0fca1fb499541bb837609b2222d3431dfa0faa180d2571cc9059e08d8e630166394408380230052009407181fb01c2399c23f847b1cd64ccc7324121835a02cc17f812082c747dc8e240c3818644bc180415f88fa399a08ec6b90d7e4a6c737411b8236122473580b31ca211940f5847d1cce07ec08380150906399404491c502ee033400d80771bc5046e00d811b1cce04748818dce823b059c72e803107e6133c27a83f501663944083815f0a2239ac0f58163225e061475c860d0166394400a97211cb2190431f811d1cde394c23c971e82bf059c72e8eb900620fd430683f3099e44cc05980151cd214ac9f2815f225e1da4b908e590c6639b4211923c82cf046c733803107ea0fcc0118029004a059c081888d116a179208dc03107ea18341f980b31ca200540fd84451cd6144473485b71b9e16040af93e5083e39743c6912f0236467c3b48e59293601ba2dbc16b030639522c0c03107e6111473585111cd202cc0af912f27ca107c3b4835e888b07ec01883f50c1a0fcc26784f50166394400a810703d611ac8fa80852092394c72c811d0c810d7e75c923c823700bc01281670562046a1a5c34500e10d260be8345800a090a0afc0b31ca2041c27a851127ca057a0f2cb4f2379059e0598e51020e00c40b382b105660abc72c8e5f1cb60fcc1fa84f50c1a51c40d7c78b0f61059e0598e51002a041c018802300520094070888d2f1e038c7338dcf1caa05fc0ee815b238a44bc04280010ed2394c037811d023e10848968e6c82373664737863f04a5046632083f4816706bc0598e6f057e396415d8e5b24e206bc0598e6f022e394c1608e5f0576396c1a481e5020e04643d940b3835e02cc72e82af0562396c72c811b0f66059c30687b082cf046c3d981af016639741588e59055e396c0b3889f1cc5059e0d780df2481046e08b8e53035e02cc72e82b31cbe0abc72d834903ca041c08cc791036102ce08b8e53035e02cc72c82bd1cbe0adc72d834902320d7c1628393073e2d22059ceb903ca06bc06f81171ca6021400a8031016639ac23c811b1b9e059c73192bb1d7246c472d82b92a2a397a0b3ceb90c36541c89c8e568237079408b8e53010a005408d8e630c3646f208dc1e5022e394c0428015035e037c08d8119006200940b38245225a4ae47368519084639a2122d26911e61834114c03f24e9059e018816707e502ce01880b308da11dc73382291cc502ce02f8eb903ca06bc08b8e53010a046c08c801500621e048cf80b31cbe079408b8e53010a06bc06f8031255643fa059c0df01960ae472d821b0f92522c6e780b31cc5079608b86748167009405985251cda189c1fd41af9caa06bc737905703c908a629290fc83cb045c72981db03ca09147318031257608a472c81171ca6021400a8029004600940f280e101c646f2122c1af1cde00a4011802503ca038407182291cb2045c72980150c3611dc12241af83ca06bc72f811b0232045c01896cb0d66183497e8e63068a39942db94bd0b021d221a2c029004600940f280e101c608a472c81171ca600542378245888a477a0f2c1170236079473184890906165a0f2c80f1cce08a472c87cd03ca396c10d846500be045c7298085002a041c6da8db70f7e39bc24684871cd639940f38793075e030c8f58783048a1e548f288110c321874aa588cb085a0d141a584fd0cd221f23dfc21b08ca045c72980150036522c30d87bb2362201c0f387bf1cd60ebc2428e64901f1f340f28e5b08ca03340d78e5f0452396408b8e53002a00a423e929108fe398c7378e6b0c36079c8d847cd822e046c0fd8e6708fe11ec2cb42038b66373a0f2c1171ca6111423282291cb2017c08b8e53010a005400d80c30f0247ac3ca919f23ca07947378203090611ec7318e670c3643cc3dfc465019a0f9443f84051b9e513403b4203822e394c042801508ca08a472c805f01861e540f28e6f23d647940668107003600bc732826d0686552c735848908fe398c733861b24ae373c0b2807683cb041c017848d1cd62fc4aa541af835e1e5408b8e5306ea0464017820303ca041c1a481b08b6f10d42ce8590835f06bc15281171ca607941148e5900be021408d8119002a00c406185b71cd61efc23484671cc6399429292fd1f551efe0188119023606bc08b8e5303ca021400a82291cb2017c15280c30052008c01284650b6e39ac3e687b706ea00bc733927f1caa39741cb82d30d721ad430691048b6f11d473192fd25c50a960118029004a038c0fd80e10902399a0d7c1171ca607941ba8119020e008c014802f004a39bc3df80e303f60384733847d08fe11ec7318e6b1cca1d2c0d7880f1142080e1528e5a835f07ec733847f1cd602dc3ca8841035e16dc1018e548f7f39bc08b8e5303ca08a472c805f010a00543df90f90f02030c8f5919f1082479488584f5227e398c30d83eb0026092a89fc4f5022e394c0f280310a4a14647358e690e964fd49768e66a217045c7298085002a07941148e5900be43e43c0919f0062442c30d83f71cc5442e1ba82291cb2046408b802f220b0a943d88e5aa1ff398c30d9514a1f3046408b847908ee11cc7358e631cca44fc7d550578232045c018847908da) (ReplayFast.packedGroup 6 0x1194a7d8dcf007a333447942599cde121c732848d1cd61e4c1d78089042601840fd84651b6a36dc120821d044a395c72d829b04e23334205878123d6096436187c123ca4f4c1f183e50cda140427e85030c4239441a397a8859f39743618eb90916120c7378e6504a608741128e570f7a396a10bc1eb03da0b3a0c3c35f1cd611ac0fd94111cae00f4291848b090639bc73281871cda108435d807112ca1d8c3b68e610f0a20941d984a70b9239a41fb84f50a3239440f597a0830f085c0c345238cd20094a34435f804a12241af82b10cd251a21afd3c91cd2107c2448e5d0f060fec27a85250a4639449f2835f0ec61e143c3478b83f60af415b82bf1cbe396c73781e9010e273a3c3c253057a05840f48e5e8f074f24734841f03f600cc1d483b3077639847328467282e570c72d8e6f0d7e250239bc0250cd24982035c1912f4a03b402d8015004a01ac72e82b1072a5d846cc87371cde399c03a846908ce11ac7348e631cca39ac31f85111f551cde08182b1004a11946cc9261024239ba035c191058a01aa395c34326551b46a018e5680d739741cd8eb900b601ac00a802506ea5d841cf8a1f13a20682334ce550322504472b803d1caa040c733805b01c6032cbd2806d0ece094ca0b97a71cb65c4492e82ce8c4f397431387690fba193c0358533032e1cac8df83931cbe0c7c19081a70e6e29d2313c0e3032e48f21a4c29d0ece47ec1a4461d87663ae42d884a71cda1afca8b8e6e8c2b124414e8eb90c1a29646168e64823b398401f841f023a2594a3c45d99ca207a43dc44ff881a106427f42a5a212398206ac0d51cb101ce0398e6d054a1b4498b42a59cba1b442408025054a39a430a861d01c2023c72d85d92462396230ece6900c601940348dcf034e4f94731840d118d176673486150da2120430e89ef0bb1187641e87b08bb30a7475c85d88c2b3ae414c82c105760afc72f8e5b1cb20e4c93885d9a3f646d43e58763059a09c472b91db1b9e065c91e8419081a398473183b32a2d0a9636884810972397475c85d91cd639544e981e10c2a396402f82a50c1a1ac416082bb1cbe396c8f897108c3328ec6e74615804a112615f862d28d10a9675c8025053a42fc8ca8e5b1b9e023c15d806301c101ce73686d10902040c152860d0a0a18b43158dcf1cb2398c25b84b90b7601cc73485d91cd639544e980ed03224c8ca568e6080e710340cb86151cc21124732846f075e0f943ff88070f621db472d80730c6a540230ac03f075600940cb924f00e639443b180652366030c09083e48b7712dc2d184b8854b120473686d10a5d06ee0d782491cb106be36d831f2b4e397c1c7922e82cf0054012817509ea14942dd8e6a82c70ac418f8e51030a058c73182530c1a00941d58403007e059c7378d9907ca201c3b6807282cf183403380250c5a39b40b380210186399a0b3c1fb08d2215a0b1c2b1063e394418c82530e4618340338015004a568c0c383bf1cde39b430a80211392373c4468035030a399c01b842114360566507876a8237103c9e840c3820622d205bcdcf016e02fc060811b0242009406182b524fd048600a802b003200b404880211cca39b42378e630c56520a08dc0672f39030e72a8dcf1cba02cc0bf80b7017e119401280c31cb2046c72f83970242171c2ec93452326083c73486b500061e9431f862d0ece398ca69881c824339541cb8dcf016602fc23280250b8a048427a872509964f6c72989610f0e1e343c887f10f9e06c494983431cb64784132412188ca00940ac85c4823739546e780c31cb2119401280b30236171409081598b1639942378e630c7e148c1294121804a11942e284f502fe02dc00a93db110a44bc18c83210ed2527208dce551b9e05fc0ab80250bb24d1473481a3253618fc31e862d1cc6534c27d88d914d5030e05b80bf01824912059c2bf1106396200ac11b1cc60484729801508ea11bc74d8e6a802b030c72c81671cd6046c73180151d7206bc72e82b5055e39bc72d861b0f62533c0ac4015816639447b080b31ca2005408382a50376058a152c1671cd6048472982a5018639640598e5100ba00548f591fb0c3239bc15d92711cb5186608d8e63002a186c12440c38186059c73582b71cb60afc7378087002a0ac472e8eb90166394402e82bd1cbe07a43c1881102b30484729811b1cc6162c4508e648187059c73580b31ca2005408381af018606ec7b091f4818702cc728861902b2059c73581af00ba005408381bb018518660b38e6b035e02cc7288015020e39540ee81bb23890a960448e9a835f008c014802501c607ec070847f1ccd059e0d78e59054a0af40598e5103d6046c73185030242394c00a810702ce47d40438e5b0b030d54ab24167805e059a152c1af1cb200bc1528eb91cba0ac40b3c1670c1a094a152ce5f0236398c08380b31ca21f948e681af1cb207ac281805d002a47d4b888e5b056e06ea0d7c5811cba046c73182a51cde186c0d780b31ca207ac2818015020e059c82491f4835f046c73180b31ca2041c1578e5b035e1f92152c5811cba0ad40dd82a51ca906ee0908e53005e021c0dd8e5a854b160472e82b5054a02cc72881eb0236398c2818015020e18722c0c0b31ca207ac08d8e630a0600540838eb91caa186473785810c3b06044004581805e021c72d85812ddd)) (q (ReplayFast.packedGroup 6 0x6e445341f182d639ac0f78e5f0e9639540f0847900f639b401081d900c6009407f926b1cb61ec48d887b70f7607ec42087f31cce1a9435386b90cd612e473285c7219655420f7c47900f639b40108e55004a3a2472e82b32f1d05ae03d8e6d0042076472a802502d602fc0ef81db1cbe394c4e48e9082d701ec736802103b205ac72e8eb90d7a03540dcc05f00f639b40108063002a1f2c3e391fb2682092ca468e650426395c1dd8049006905ae03d8e6d00420764031802501fe49acbc78e5b0566397c3d887b3101603fc0f7816b070206e20b5c7b10f66471c10d8e5506ee097434f91b1040e05aa0f7c7b50373394c2c58e6508e647bc45141958e5606f20aec51902e9035675c89f480fb0a7423484070c2e16c440f91e523f64ada03dc07b1cce07ec72a81951ca2077402e80d51cba52dc1238e6f02ba398c31595172736007c0f88e6500fa39ac9fc85cd0f42539a0aece55032a39440c0807b1cce39549238e65032a39440ae85031cd606e40428894837305740f78a2101aa3974a5b81951ca2017472a81dd00f6399c0fd8469109e1e840ae85031cd613d41238e6f248e39942438025037107be03d8e6703f611a40ca8e5100ba39540ee80d51cba52dc42787a10a0639ac27a82471cde491c7328487004a0ff473094850373539c2e385c482bb39540ca8e5100f6399c0fd80d51cba52dc23491cf01aa3974a5b81951ca201ec73384691caa07740fd845d041239a41238e6f248e399424380870012003472d815d03720fac15d91cd07fa183435887a51cc207bca428e6b0b9a539a104c46903ba060c20284fb06fa0034104424781aa3974a5b807b1cce07ec72a81951ca2077402e846d0d7e091c73183091cd2060c4a584fb2dbd0c26731807b1cce0c241a3840a86fb060c20284fc848f01ec73380d51cba39540ca8e5103ba06041cd816b1cd6173431087a90f9e4f2a06ace5525b201ec73381fb032a39440ee805d01fe0354737846d2226443c03f81811cae007c0d282471cc65e4c72c82ab2b2e54b2123c07b1cce0f74184894281ab01ec7338e55004a253c1cc8e63248e399203dc195020252fc0ca8e511caa06040b78e6b01aa397403d8e630a06193c03985050db6199c73793010ad22e9c5cf869917450356123864f00e639bc0ca8e511caa04040c0910f003e43f4bc980d4848f52dc75c864f00e639bc0ca8e511caa06040b78e6b08f2077473191030a06012c22e8e6113863c4c72c419586fa399c0ca8e69033a410a0cac64f06fa399c0398e6f048e04041f18e6b08f2148c8ed8e5709ea39540318025032a172c2ae847d00f6397431087a90f421f3c41f886b0b72396c3a593dd1cbd01ee23e8505129201ea2aece55048e0df473383e31cd6172c0ca864f00e639bc23c852309ea398c881804b1cc2523c1ff88030f4e20ec310855d1cba1c9c28286db0ccd188675c94e287c739540b7851507c5148e72a81e11cd655cc0b783e3832a39a21bec2471caa0df40f081db1cd6394c2928e63248e3a6a1bec247004a0df472e931101fe4b64291839907c639bc7358515090a149473492070c95148e1238e551cca491c73185190a4639a21f1c5ad06fa39749888e6125b216342488247004a0e6473783e30a3239a42f0841116ed0f8e23585ad06fa39749888e6101fe16340fd8491048e13d473183fd07560f8c40191e51082207c2dc84a70d321a6c03f877d033a17844d64399890e0ad4bc74247802a00940ba819d1cd218843368e631cce163420282471cd6178427b8d06848f005401281750cda399c3108e631caa491c7328e4706fa39741cc8e592622398407f809103f657b412384850a025e3c14c93428cdb188473195ed033a39a40bb8e5502de39ac0f085cb09ee19b472e8eb90736083c3d291e525e919b632780731cde476c72b93110732581a310c19d1cd205dc72a816b224e39ac0f085232dc6399a291ce6509220df472e93111cc2116c9f5979a86fb1634a5b82c51caa07ec248837d1cc60e6c2918177033a05ac1078e6b0bc21e840b691271cca4fe478b839f1325148e72a81fb0922005401281750a3214947348e6b0bc2065423588d3119e469a1bec5231cc20df42028e69033a52122c6ce55002a17342e795d11cd5148e1fe837c89fb077427d81b886fb39541cd82c5074e2d72184c3dd09fa0674728830923ca0df472e85231cc2140430693cf0815148e98780cd0815140623483fd25290df623493112226398472b83fd075616341f2430989fa06747288e55248e39940488061004a1e2c2808e5d2f1e444c9e78e570c1a0c241be8e5e8a031e9472a819d1ca20774234806103f60a84a7391eb0b9a021444a8e6a89fb39549238e6508d24c0403f948500fa13f472e80cd1cc2007c8f283fd103e3a0c3fe440b9cc6102c7aa8e5888170de47368e55248e399404886bf0542018c234806103f6009420587cb0f9e479427e819d1ca207741cd8781125e33c448844fd88d201fca42807d0196398400e83fd0756094c30683e4869739542348487091a399473592472a0617342d88e6c868f398c72c834b1cae08541a38e6f291647ec3e5840b9caa0e6c9e5434b853a01840fd8465019a3d547378487091a399473580890f2633343c0884f233e1d8c1a58f1a868f0a742438e65091a39ac3c9808903f6) (q (ReplayFast.packedGroup 6 0x398c20789b100e201a403380650c9e54bc9b8407180fa39bc010864f00f6373c012807102b2396432382ab01e249ac0708e5b04060acc04387b11cbe1edc8fd91b510821d8c0b5923d02ee059c72893e503d24a0c0f2416b80f6373c20d84231cc239a4952928327ee39aa0acc07100fa39bc010864f004a498423281591cc6216c0b58e6708f611fc3608e651cd601ec6e78089081e085c2d9875882d701ec6e7840f004200540fd81e71cae087439193d91cc2140401f88070eda204a0acc01507da056401b824f2251056603d8dcf05620084012888d1cce108435d8159102501c6010807b1b9e00940388e590e6e0ac4a088e5702d6079c731888d030e399a0f7d18104a5079e03d8dcf007a4cdc732847b03730864733407180fa39bc03d8dcf004a0aac078926b1cb6080c3d891b50ec601c4731847702dd01c603d8dcf280a01ec6e7822900e103c6155802100f6373c01280df08ca05ac0b78e63111a12242418e671cd6399435d842114b203c40f381ed0436394c72f8e5b06aa4fb410a8e5682df103ca4b416b80f6080a03ec02100f6373c01280c3056a399c07081fb08ca122c2438e631cca495c402919f02d64cdc01e8e57282201f472c416b804a00840618e6700f6373c2438e650916398c92b88070eda20148cf848d1cd6119421081fb00fa396431e807101ab01ec6e78015000600fc01e8e611cae08749ec831d04cd01f603d86591b9d01ee012806300f639b4010816b1cde05bc306807d01aa397415a81ef0d52038206ac16f0c1a0354731807b1cda07c40dc8e6683e301f40b7860d01aa398c0b58e6f00f639b40108063004a11a420386c3048e0afc07084870696399440f83af270501f603e8e5900f639b407f8e5d0202399c36180d51cc6101c2348e5503e239442c685b110461f3c45397a883e301f472c807b1cda03fc72e81011cce1b0c06a8e63080e11a4071816f0c1a018472a8063002a07740f885b1103e208c40d91e50f9e0f9428083e9114e00341d78e611cbe213c732804b10ce3ac20f8c16f02d639bc03e8e590c6e040473380ff1cba038c066860d01aa398c03d8e6d1caa00942e385cd1cd607c414f8e5f0632518c2e241f183ba101c234806103e246cc427800d07c907c6361924880fb0354731807b1cda0404733840708d203fc72e80e302de183472a829d04ba01f20b7c0d51cc601ec7368e5502de396430b81f101c603fc0808e5d1cce01f414e8469080e09762c694c91e5107c606a8e6300f639b40b78e590c2e05ac73780211caa018c01281f1048e397406182b50732399c0708e6508d2101c24683af1cd60f948869134848f396406a816b1cde01ec736802100c6009412380e109020d1c733424780f639b406a8e630c2e05ac7378e5505760b0472d8e5f0f6244dc45341f181aa398c03d8e6d02de396430b816b1cde008472a8063004a1ae40f78e5d0d86399c24080e10582397c1cb839f16cd07be06a8e6302d639bc03d8e6d00423954031802501860ad41cc82eb1cce0384732838f03f611a4203848d075e39ac1f281e10b9a200c8f287a7103e083c250817713ba4faa0b7c16b1cde395415f94172b86500cbd28e5b003a395c887808701aa398c030807b1cda038c07f81011cba399c14d827108d259d206ac16b1cde05bc0f780d51cae07c472c94272b8507c60b58e6f129e397406a8e5703e2207c8fd829d2a5903560f7807b1cda05ac737894f1cba05bc0808e670d86032ca018e59053a07c441187cf01a907c60f7807b1cda05ac737894f1cba05bc0808e670d863ae424581f107e9081ebcf8e5083df01ec736816b1cde253c72e816f0202399c3618eb90042018c00a860d0c7e396414e81ef0f961f448fd88250496084c10a8e57009200d40f8c3b3077639847328413094507be0b58e6f129e397403d8e6d0c7e396414e816f0202399c36180d482df05ac737894f1cba122c03d8e6d00423954031802501c20a6415f82bb0582396472d8e5f043605bc306824b23f61f2c94794cc82df39540b58e6f0582397c15d8e5b129e397403d8e6d057e39640b78e670d86229c8f887ca82d701ec736816b0c1a184c3088e591cc607bc72b9403019607620f7c07b1cda05ac3088e630c26396430681ef0196509c12941ef80f639b40b5860d0c22398c3098e5903b3443c9e7894882df0404880416b82de399c03d8e6d02d6398c0dcd1851cc210048c2810100f64754b218b7882df05ac731807b1cda0de472e80ff0d764c3c3cc416b8d2605ac03d8e6d08fa399c35d816f1cba39542448e6b08fa399c2e6807b03722ed45d4976d0bbd06e6066807b22264c3cb21416f82d6120c73280891caa122473581e108fa399c2e6807b1cda1aec0fd8465019a1a4c16282a10dc624ac252930f27d505ae03d8e6d004200940b58e5902de397407f926082df05ac72c8e55037239ac0ec8e5f03be0e5c0b78e6708da07ba0b7c10100fe05dc0b741ef80f639b435e82c50d26399c371892f125646420ecc07b1cda1af416286930042395415e88d71cce1b8cbd28f1708da07ba0dcc07b1cda1af4162802103b21a4c72a8063004a11e40f081b91cbe0af407081011e2e399c37181ef925e0e6c8c841b988f21d2c45386a510121f1a0b5c07b1cda00840ec8e5502d639ac0f081ef1cbe07c472e8eb90d7a) (ReplayFast.packedGroup 6 0x1b0c24882c5015a398c31f86e316f902b6306807b1b9e108403886c306f239bc24684871cd6399492b91e5103e0ba203ec07100fa398c056860d0c5a39bc061807b1b9e06e40b340c38d7e11a403d8dcf08123ae43b1876d2366209413940ad80fa398c03882c500f6373c01294031cae00f40b3876b0f9e50ec129825928d101f60388eb900f6373c02d8015004a18cca40835f1cae39ac01e846b00fa39bc15086bf02be085c734939b1cca02248ec80f1231d01f631980250916030a038c07b1b9e39740388e6d01aa0434733807d1cb20ac4319818680fb04347338e5d01aa01a403e8025015a395c0ac8e5b0f621ecc8e3816b0376399404880e1056a0acc7378e5f08da26ca0ddc0ad1cae056472d8e5d00fa1ec43d991c702d6043473380d500d201c4736802508ce26cc72f82b301c2249c31581af9cde19ac494416b84360a8c043810d1cce397406a807b1b9e016c06f84650912120c2458e6b1cca39bc2da874d245505660868e671cba035403480711cda01ec6e7802524d605ac2ff84830d723984732803f082a2592056c10d1cce397406a806900fa00940568763236a51cca468e5b1cde122c93540ad80f6373c01e81fb002a0094409923b083e05dc0c280ad1cd1043672e802500e239b406a847d02b2043472c4159856218cca34410d80e239b436d80d508fa01cc737802500d249ac72d85bb27de10dc03e87490896114c7328e6108e619ac1d68429101a47ec3d840d580fa01c47368e6301aa043403986db1cde12dc2dd8159035e0b9c21b847700f6373c1578e5b0e92112c2298e651cc219ac201842924da0f920d7c3af075621a47324159896e16ec88b410d81aa398c03e80251cce0564732810d1cb649ac03d8dcf24ae201c3b6840903f624b491e410d82b23994731807b1b9e399c20480d500e239b4012810d1cb2112493087a31cdd043603e807b1b9e495c086880482b3399c0ac80d5004a02449308e591cc601f410c8e6f035e556472d41af88d201ec6e7840903f60a8ca4b416b855e161a0acc0d5004a02449308e591cce398c0388e6d0da6086473740d59cc601c473680df02d61d1c10180d502b2490c1758e6f1cce086472c865f11d1035603e807100f6373c1c780d51cb239540dd8e67043239bc24681af1cd607c44014219855608620ddc07b1b9e3954076846501be03640698e6d00b60094039927f08f6089c7378e6b1cca078404491eb0f0247948fd87f1113606ec728421980f6373c0fd8f1c835f01ec6e78073090e0c0473340d584061d1c47480711cda18b4737863104060b7403e846500f6373c06a8e6703f6096c73582191cbe0c7c72897271ca9035606f80d901a6009493f847b1cd6399406a81ae84330ab4038807d08ca39b403d8dcf03f6102412d8e6b0e9607b449d8758840701c403e846501be39b403d8dcf25a20b9c73786b90db6399c0fd84090eaa4cd4a458e5903ce395c01e81670ec61db48d9882524ae129c73284851cd6173472a41e78cbe50420b5c07100fa398c736807b1b9e05ac73381e725a2121c7329257100e1db40b3803d259a395a0f3c4651cc601ec6e7807d02d6399c0fd84090eaa4cd4737948b1cb2079c73284851cd6194472d82830e9107c63d3879a83cf1194731807d00f6373c0b58e67081207ec99a87551cde522c72c80711cda1094247825b0dae1d220b5c07100fa037c06c80d31cda01ec6e7802500e61b6c93f847b1cde0b9c7358e6502d606e601f803d0a1905ae13781af1cb205ac72b86351cb619ac43c41af83721d8c3f591b3113606bc728416ba91a54440b541af842e06bc18f82ad1cbd06e603d8dcf242639520b5c26f042a08ca0b3c409102505762488415087a25941d688130d2a1d8c3fb842881e305dc056c15d1ca101f603e8e590c1a01c473680f102b239bc30d8e63273602b473386db27de442423e82e50b764c62056c0711cda03c40ac8e6f00fa396430d8e630c1a4e6c7328473011201a4155807b1b9e016c01281fb015a0abc93582e309120a047358e57042a333496a415f883e172496d8812815b07ec0388e6d01e20564737807d1cb2186c731860d273639942398089055601ec6e78e5b043619ac0568e610766441c1fb96c72c7e39ac13785b521de1f04734947709f102b6335849108e600fc20a843d01590566369914c81e301f472c860d00e239b407886d30db60b647378e670556186c73180251b3201ec6e7805b01864e6c2448e651cd602243a640f180fa396430680711cda03c496882e71cde037c157861b1cb6398c8838e6107ea4e6c1d48e6502b2399c9f785bb0d1a11820acc47300f6373c0fd841524b62502078c07d1cb20b5430680f11cc6186c3568e6e81e301c4306807d1cb203c473380252736030c2448159091639ba0acce6b1cca119c044807b1b9e016c155874c818701a406180e081e3183401280731cde186c731847d111a030e01683f480fb18340388e6d05625044a0b807d1cce1b6c97d82e680fb18340388e6d282e396c012807d1cde0ac4a3480f11cc601ec6e784090ca239ac2428e650cd62dea03ec6d30d5901c603d8dcf004a0084038860d00fa396403387372822395c0788e630c2239bc06181b881e30ac403d8dcf030e057a03ec0710042009430986171cde398c15a925e80e301c403d8dcf00d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c94f410d80f6373c03e8e590166399c01280071cc601a40788e5f27ba396c07b860d0f6246d43b180c31cc2002c72881e303d6394c735808d0a3a14440708255044503de0788e5f001602cc73380071cc601ec6e7807101ee39440f58e6b0a2239a4883811c81ef02cc73380ad000e398c03e8e5900e23ae403d8dcf0a3214947348e6b083e17249cd83491cca207c250861d27d503c600580071cc607a40f68206801702cc73380ad00e201f472c829d00f6373c75c80f11cc200fc20a80c311e61d8c00591b5048503c60788e5b011e02cc73380ad000e398c034807100fa396414e807b1b9e3ae402d8025076604348f580891cca120c9ee80e11cbe0aec08d80f7224d046e0038e63011239942419106821b03c472d808f0166399c0038e6300d201c4012810d07ea4f7407083f31cbe0aec07b410da3f601ec6e7805b00e23ae4056807d1cb20a740038e6309063994044877b0f22122473593f90f8e02cc733848b1cde1afc169838f01e2396c012810d1cbe4d741a183550486394c00781b0821b01c403e8e59053a3ae403d8dcf00b6001c73184831cca122473593f90f8e02cc733848b1cde1afca3d40f1815a01c403e8e591d724b5a061c03f082a204a059c0ad000e398c034807100fa396414e807b1b9e3ae402d802508fa02cc039802101c20aec72d8087018647ac8d887670c1a4ca415240c38166001c731806908fa0094039802101c20b0406140b3800e398c059860d2dca03c47058525299502ce0598e651cde001c731847d004a01a407880c327ba396c335807d1cb202b4038829d0f621ecc3dd880b0fe61a8c35c84b7086e10aa078c0b31cca0224078807100fa396414e8eb901663994044807b1b9e016c05680071cc611f4122860d22125b9427f8e611cd200fc28c928b231d03c6056807100fa396414e8eb92379030e4a98e5e8167001c731939b0c1a01f401280071cc601a48e88071058a39bc05982c31cbe0eec048847d015a396414e8eb9002a449c89984f5222a39442909407006a00dc0598e5f000e398c89380ad00e23ae403e8e59053a13d488a8e510a4a39ac3a581ed0a3239a403d8dcf00b6505449d918e8167001c73183bb08fa02b4034807b1b9e01c403e8e591d7200949ee8e5b21fa4e6c3068c270f6242fc73091b5007e1d8c0be84191cd21464bab8e5103d639aa056c0071cc602b473380f1021a39bc2399478815b030c735807100fa396414e8eb900f6373c05680b30bb2397c0038e6300d211b42338e6f1cca0244891410d804a001c731806901e239bc2398e6523a2179489340f1818639ac038807d1cb20a7475c807b1b9e02b405985d91cbe001c73180690242448a061c07100fa396414e8eb900f6373c05680b30bb2397c0038e6300d20094235847908e2399c7378e6505824742059c0ad1ca2001c731806900e201ec6e78025250639bc0618e6b08d611c47338e6523a202cc72a40c3a50639bc0568e51000e398c03d92a50a22398406180b71ccd030e03d8dcf017e001c731807100fa396423384151cca18547d540ad800e398c034807b1b9e01c403e8e59002a00944e881750a4214642928e691cd611ac23c84711cce39bc732807302420eec8e884230576396c93891b50ec605f499480371cc2597cacf9108800f005401280ad017e030c00384f513a205d2056c07d1cb202b473380d500f6373c038829d01e23ae4a4b840d1cd2278472a40f180fa39640568e6701aa01c414e807b1b9e3ae400a80250186001c27a817502ee459206ac61b01a9001e061806501e211bc23a8e65000e39aa078c0ad1cce01c403e8e59053a3ae422285b701ab185c0398e6e800f02b4733847f00f6373c01291d1000e100cbc68ef30969001e0568e6700e201f472c829d00f6373c75c954d1cde01cc15d86171cb61ec43dd91b5100e1d8c1f3800702f9030e038807d1cb201ec30c40ad87ba01c403e8e59053a01ec6e78eb9004a3c841a3840908d239bc0568e5b011e0aec07080651ca23d84458805b23d623cc8fd8344815b01f472c807b1b9e01c47908e6f07ba0d1c0568e5f0582030c7b08e5125ba023433a40c380fa396410d808708d201ec6e78071053a3ae402d92d4815b01f472c821b010e11a403d8dcf00e20a7475c805b25aa11a403d8dcf081201c403e8e59053a3ae400a802503d2394412187bb236a1d8c0be923d000e05dc0ba84f525ed01f603d8dcf00fa0adc72d82bd1cbe01ac72a407d80ce009403e8e6723a2399406180ad1cc5030e03e8e6700ce009423e80e1005a0084736863325d902b603e8e6700ce00940568e6b08fe23340708e5b004201cc0d740ad80fa399c038807b1b9e02b420780731cde3334150846f01123ae403d8dcf00b647ac3c091e50fe2030c44d8e51063e397c1c9922e81870a8475c807b1b9e016c9a087630c1a500c72b9287247502b6237808900fa399c03380711d7201ec6e780ad00e639bc15082170eb223cc306803d0da102b61d780711d7201ec6e78025004203842408e6f0c221af451a811b0f9e2164403860f0cb61db474b407d80ce01c475c82c500f6373c02d802500fa39b401086c30842038423280ad059e398c1bc8e6f091a121c7358e65042e02240618e51063e5c9472f40c38a061e5c4658003100e1db40b340ad80f6373c736842100e2) (ReplayFast.packedGroup 6 0x1406382271cce01ec6e78e5502fe038c8dc924d225e00fc01e87691cc2395c91e85ff084239b2006c001053e397c1508e6f053a396405e80071ca2001407180cd018a01ec6e780150c7e0c641909667030a13d4a4e97a30ec5000600080bf000e394400280e300f6373cbce800d1cc602fc0038e51000a038c03d8dcf00d6395c0378e671caa05fc91d802523ae1d8c9ed87cf0f0a058427a920f1cda01c44a88e6e80e300140378e670206397472a800d1cc61af423c88a71cd6558472f406f801a398c03d8dcf08d611b47358e6f0c7e0d7a035c0050196003473194811cda0874003807b1b9e094c31f8e6f250639a49f281a308462882006c0071ca201ec234847708ea399c73780b71cd5002e00981631cc100060038e5100f6373c0c280071ca23d84000800b1cb200340038e51000a038c03d8dcf00b61e22006c087010a396c2c08e528017001c728800501c601ec6e78e5503ba4912000c0071ca2397c0f4800501c6031c03d8dcf002a002c72c800d010e02240048e5b1cca08940008e6112ba395c72a817f004b056c8d1923a800300340048001000e39440f4800501c601ec6e780251cba040c7338e55082a05fca09806e804b00340428e530012001c72881e900f6373c00a80251caa05fc1cb815b242a1e340df87f1032900360038e5103d20014071807b1b9e016c42791eb0f42473400680071ca207a400280e300f6373c02d8015004a399c0818e551cba478c1cb93271ca65e244c4400d800e39440f4807b1b9e00348ec8e5c802708749ec400d800a038c03d8dcf00b6001c72881e923d6473400a80250cd23954391817f23c60ec472982fb2f0e46aa005c00704820c9a003c07b1b9e39540c8806b1cb2001c0b68013236a00140058e550206399c071807b1b9e016c00688bb24e21d9c72d8071071e01d403e8e5f03be5ccc4e7860d28fe39ba03ec00702da39541aa916b03a251bc2b2820480eb01ac72c8013236a49c472d800500164fb472b951f21b2397a038c06b1cb2004c8da92711cb6001c0b68725000a002c72a81031cce032c03d8dcf143e0b6c03896e704ca084c28782431cd202f403a407180d6396400987eb1caa0d0c1c18e5f03be1f8a035c00702da004c3f580050016395403d8dcf0cd20c7c18e97a51cbe0e54035834306f60ab4737863f017218b4731850f29a62882035c07b1b9e00140058e55063e397c0358e5b072a19a4127800702da5b9c16d8a1e80271d8c006c005001639540818e67000e038c03d8dcf001a39a428c8e630812064491e400d883e064c91e400b800e002c73185191cd239740068e59053a01ec6e7800501c601c420f8e670026395427f87a703261834b90407180f6373c72e800d1cb20d243d28013800e002c73185251cd614647348e5d00f6373c72a819303c2172c310400b9cba003472c829d000e13d40388763236646d4005807d01aa092c00983e680fb01ec0828004801701c43b18e5d001a396414e800709ea01ec6e78409081a399c73480d50a2a002c735407180f6373c72e800d1cb2001c27a800501c601c473585151cd21034a0a923c80e30a7423a8ccd000a038c03d8dcf00b6111406a8e67081201c2006c007000a038c062807b1b9e0054392831d001a1d8c943949c80e3499c0008166801b01c4731807b1b9e397400a800d063e397c14f800709ea0014071805b236601f4736840f0c4e39a49138e6b08ea085ca9d407d863e397c14f831d000e1c9427a807d0c1a18a400587050a3e39aa03ec7eb00f6373c00a831f1cbe0e4c14f800501c6032c02d94031cae01f473492271cd611d410b915927f20dfc72d8e650e961614737407d80f6373c0cb807c80e30c740038725000a033429083bf023100360b68006801711d48d9800501c601ec6e7805b07d60034666884e800f001407180cb018e031403d8dcf002a00940ba817713a2001c731800b1cba01c472c831f064a0c7472f949d0ec61fac0568e57043a4f6473093230c1a500a056c17700f6373c03ec0ef2f4a3952038c00b000e398c002807b00e2035408240718016397414e807b1b9e001c7318015004a05d44e88177000a038c991824902de39848da8e6d0ec65dea005c0071cc60054012817513a205dc00280e300f6373c0818e670812002c72f831f1cb248f43b191b52a72001406680cb0c365e44737400b800a39540818e67000e398c00a802502ea27440bb80e300f6373c02d81df0016396415492e51cae01c4306861b0c2e39bc73686d30bfe3984bc197231cca1d9ca98884480e30014071807b1b9e0aa472a81df0206399c20481e48017001472a81df000e398c03d8dcf0206399c2048015004a05d40bb80e300b619a430683952b663994bc28d510ec61d9c73787eb23f2273a003c015004a05d40bb8005019a01ec6e792b5000e0414bc19668800f0054012817502ee001407180cd018e01ec6e7810323423974937829f2f523962002c0071cc6002c00284891c15001607880b31cce02b40038e6300d201c403e8e59053a01ec6e7802501861d8c8da92710486092472d80050c1a023c7d5929901c2399473082bb02ba39ba061c0f10166399c0038e6300f6373c06187ee81e302cc73380071cc601a403d8dcf00e201f472c8eb9004a03c472f93dd1cb603dc30687b1236a1d8c08685191cd2)) (q (ReplayFast.packedGroup 6 0x2bdc31a8af515e22c0c22588af2a7d18d638f856e8c5757f4579462788ae4ce2312c62506d20dc4579462598820db456a46218c4232fa311c4b10dc11886692833518b5187639d873f1961186e30d81db03c63da230dd4c71ec51866ba48dfd03ba37aa30bc6171eee076c7b3461783c607747ea46158b32177a0ecd7930c6600cc0ec80cb04a5184e3b893068c230394aa64071ab7e4d1c038421f843e0f8a28fc51f1ea1183e03180472ea917be1b18ab68a57132c29545e588da1cc22ecd0d70d7a41ea2e6c5990b7e164a2e4c1f50746486a2e1c087053647aa2ddc103097116e627a83031a2a150453a45b78e8e178a12dc25d04b516ce1818a8f1a1a155c6bf45b181aa554a2c6c2ff08bd161e0cb864c8b0b5d2c37f936a8a9b16142a6965b18e516165238a4f0a92292a2a6c5570a9a314a2c0c4990d9901d626180750ac6102c22983b309d515768c2902c8aa3126c47345479e1a3c2c1cb8f028a4b19ec33e8c6a8a4700c400f81528a3f5b1ca6a42bd81860af4190451581a2597c28a42cd987a2bbc0958caa81e7077c07982cd2a3a083a28ed145127d1456392919d12f91436845829f20f5141626193a4824b14145708127024a31ea282ca87142e04ac52844ff8402291227ecfcb10921c241e484950a9206c42eb81c728a913e6384870b1885136634b81f0895f1c243858b38894b2dac51783331685128e06590d92df1121e5af8483866a2cda23dcc6b1a9e0cd4665447182f652ba186c7d7061911be28a931b274511ae37e870323911186ab6836306e22bb222ecae708ba2b6222fd29d0b29117657383671865114e097813f006908360ed820c889b1a0c8aa444b8a6e4e7a08bc2ff022d112623a9278841303d4104444581ea252a220c717296910f6203845e885710c499d427b8cfe09ea214c46d0ff90df6017837c884f1a448af411d8e420472207c26f131d102e2b1920887db1c8432443798e4e0de21f3c5a3095d0f8e2cd935687bb130cba343bba28a5a821d8c7112bbd0ebe031971a875b1c242204399899623521c0c2ff2d5d0b5e34582d686ff1c1cab7437d80365ada1bdc59d2d8103e607c88dc86f31c3c6c34229845215421bbc5eb2c150d7e17e95f08697014c8b7434983ba0604107420d81ce08321a3c14b029e01549ce434588e210e42e684272c6244ea1a1c5a30bc50c96200895686431beca9a40b7816e265c206840507fe38a205bc0b7064210642088e308643424c20f8e24816f02dc84a43098df21c040be4301ac7205aa174c5af29550b8e34792f885a71a6412242bf900e14020b1c68102c50a962f494a10c860afc152422f849e08ba167c70926bd0b0e2d293b507450aee09d81aa856f511c39642af8b4a178a152c48d0d650a662f4936a85070e4c43b42818e9e452c36440ef8e1203ba13fc3730d062272139c5a12e2509c62d195ca816f02dc85b42678cf64fa2132cc8f09b22d0212ec25d1b4a1a746d5425d8d2e1a646d1425b9b5236c434a8dae80b7020c02d80e529890966390852c84ab26a409e91728497170c4bd424986e60254878827e848f1a14bb74245988a1b12114c2290a862a02114c2290a8e154c67c422994d214e45354227a6ca2a2467d8a830a8a354a112d33f2831088e1788363061902ce17d83830166319a0dbc1b72bdd07be195832d057a07ba10dc6870c090866b418310842f1a640f8421385e65962103c38305f64da208dc16d230e046cb2f96f0840b26749704203807a19120fdc257269507c68c5875283db07b40f841f9897e1c4c3b041ed8b3e0b0424683a703da1aca0f8c2c103f2167c0ea81b7071907b6367874883cb5604b7641bb8e32503431141b983722ae41b08ab683730dac1b28ae483631c249c441af9c5210ec71341a3a8823e720cbc3bf07e5065600e802f0299064e23a850307d5061e12b807082ff0bccb708c7e82fb0efc1fb416f89a6134487d416b8a964d320b3d30d0c0d058e24c86c482bf1a2487641178706319c08b832a82bb1a2c16e86e482b30f54a8641219eb64b8208ec5ef07de190a08dc0530092069a08cc2f322f9043617985e92cb231ba082c7071e1103de2d085e281e3125c7e340ef824e4d7a06ac031003e052a061c6fb0e060caa05fc3e10c4902e606d8252816f265c20a8e3281671c7ca54917128da0cac1d0944b2d4a3ef2056c68b0d2212da009c067002501f66fb88d080f7130cba540758ac64db2039c3730d0a3142038c67b0ce101be347860880d716a4afa403f86ca30ca01ec7010df20ca2012c46b03da213a00ac44d2722007caf1401181ea4b7a006c2b1043a504417395e100ae002e8b9823e800f0144758400581da5c9a000c0251cb2001c728807b1b9e39540bf8001000a038c00a800b1cba0414150829b053e00347378e5b1cbe398c0398225081e48f401f876324a2394a005c0251cb200040038e51000a031c062807b1b9e005433480111cbe00f472d879f054e395c737821d0c7a0c64005403d8022397c0128e59000e394403d8dcf1caa05fc00280e3002a089401f8e53249a00dc01e8e570502237a008c0050206399c0128e59000e394403d8dcf1caa05fc00080c1017a038c15689e51cde01b43b18011298100fe9f993c50b3e027a012c001002a0aa41518e5f1cb60094729949127e500960038e510002) (q (ReplayFast.packedGroup 6 0x1e341438f6b1ce63e2c7c6819f1dea17fc0e38f87255a1dc428042878092443c06594032a4e02f43c6860d02021dfc2ff82871f760d567408fa3054f10fc02183fd07561fe4280428780c6012488780cb280647fc062821d2a4e027c05e8287033e1e3403086290e4605dc08080e30efe11dc1538f711cf63bec04181c723560a6c7ca42a7817a11dc024910f0196500c8ff9527013e0a1c0cf85ff2bc219843c6806102ee038c889877f0d7e0a9c398839f0c420ff473a80831eda39d47c986491ded0a9e0318049221e032ca0180c5043a549c314872305350a1e3c680610092443c06594030c520874391810101c6033406480c523fe1dfc0318e7d1f823ed47b9808308ee1afc0d2860f07360a1c18c81610772116c0d18fa107fa32cc6788cf4850f1cc47cb823f03be09bc8e140bda22647fc05e8f89033a41da05ec049221e032ca018063018a0874a9386290e460a1c13780bc850f027c024910f0202038c8ff877f050e3ea47d68f6f1cee3e9c0cf86bf1df24cb41cd91c10ee90a1e8ff817722261dfc18f8199033a402c7a78edd211240740e3970081d341dc7fe8ec9033e1a7a04fd113013e1964024910f0196500c031821d2a4e18a48a782870e461dfc07486c082c30874024910f0196500c39191ff063e0c641e081a481d30314060c2fb0d79027e0318049043a443c0659403018a549c3148723013e02f690e80bb85e61af204fc0c1017a012488780cb280647fca93860d02ee0404889877f04de027c14380bb01d20a9c14f8161055a0d54818819f1e6217fc0849019057e056a1aac77f23fe01248878101043a09bc15680cb280618a4391860d018a444c0318355033e044c848839b06320f049ec86c108b642ac3bb838307fa32ca1aac5ff06aa4cc40bc8ed9057f0afc3c7435580023d2c3098500855b435c8158ee9033e4cc47ac4161818202f40bb84fb02c21e3c40383e9291e10142ff90a4854f41f48018793080a1942074c0bb0092443c065940323fe549c05e860d02ee040488982a101d213ec224840507fe17fc83840e98176018c024910f0196500c8ff80c5043a549c13786290e46444c3bf80e905370c6435e40e985420ab47628ff920d64cc40cf8f3a817747fc13780bd222602ec15682a101d20a6c18f819d20d50a6e024910f0196500c03191ff018a0874a9386290e4605dc889877f1f1a3e147b58e73033e0c64bac8ef50e9613243308041038e15cc2e3931481d302ec15082ad0092443c065940323fe031410e9527013e0a1c13780c10c521c8c30681770202444c3bf853301d23e147c586d106325d6420281a50c1e0f041d483b70d82068c1aa83e481d30a8415680bd23fe05dc024910f0202444c3bf831f03323b148348ff91e76173c02081c7262902ee0318049221e032ca0191ff018a0874a9386290e46040488980bb1f2241f4801831f033a0c7493e816d20da420438283950cc2101415340bb80c6012488780cb280647fc062821d2a4e09bc06080bd0c521c8c08091130efe0a7c14d80bb01d20c7c18e927d02da42348078705080a0e6c33082a78992598466040e98176012488780cb280647fc062821d2a4e18a4391860d0202038c3bf8fbb1d023e6420283192eb2069430783c107520edc7d981a30d4603a47d1429b82ee06740cf8f771d023c0402081c70736025a05dcfc1063e424204fc26f018202f405d8049221e47fc0bb80c922261dfc1e583eb05361e243c8831f0332067418e816506ae3d7c04f9031210241940de8e95235d0a6e14d82a705423fcc75b90552662067c79a429b8f260a6c8328ec31fee067c9988f388f2742047689003033e4cc47a24791a2261e243c843eb8092443c06594030c520874391860d23fe05dc062911300c60fac3c4878d0f233e0c14d8f908f1b012488780cb280618a410e8723018a018c3c5c31d0d791e2688982ad054e0a847c0831f20a10fae06080bd09f605843c7880707d60ea43c3d65f0d79196632c9079054e414a32cc29b0542417a224c65902c107ae0f58503292a11223c1c1dd03d24022042c08523b90f0604887050782183a3bed09b087e3b7a3bdd019087e3aba3bbd0ab087243423b6c08d0d79078e236805d010a078c08585e5238a03d47fe476b819e242c1c6476787364812352c46d05421afc3524763a17a54cc85247598e4a14b4a6a87030e951d5685b86bf20ed021e043808301123af23a9c4c909e11d361d587368e9758dcb5146758cea400a39bc06108ee479a398c7230dc51cae22984ee8dc70bcc19546d19f163dac2e78f8c8d83559414943e587ca03ac07a8e7087cb1a8c250881f104247943d383e5041a3e6c73b80e91f491af638284d389a6134401a46a78bd2294a0d1d441034639e421f8fae8d471dcc3bb91e5104a0f942508fa90b9e3dba0c1c1dd0306056a34fd3311e7d1a6e361869197822dac19a90e4841b41dc7fe8fdf1d92173c106446788d211b423390b48ceb082483c466d8cda13ec1cb90748ce3030c12c466d9f2a13ec843466997822cb41648b6c8cb73e2c9988eca894f11b435f84a68cb311dc3ef4651911613ec3ef464b8216464a324c1c7235518f6a0c893f0c1118aea6d8af922da2bdc31a8af515e218f457d866315fe126c3159147160518ae1e383c90c5518f631e935115fd18f6a6d8af922da) (ReplayFast.packedGroup 6 0x1c8c3c5875909a61af4b5982ff263a44840d2955f127e1784b2582a4801f1c8c06280630175002610e8049221e032ca0187230c1a47fc0bb810101c6033406480c522261dfc03195270c52027c2ff80730a661e343ac800900c2003c234801106aa01747c38f6d1cea1afc041844510365e0414d8f9280bb101428082a723ca39cc738881f0b9e129a008c469080a082427d81eb07d2479440f805d094200443bd405d8a66171c2e28eab054e405a008c4a709423fec21f8e9c801f1c8c306817701c6003c7b890131d4e40ac27d83ab07fe020c23b81eb0e6e5c7c81387830ef23f42007c0c50a661d64391860d02ee038c06680c90022003c02e84fb11161e3c403808908ee530c8e74089a14a0ffc3b1405d8c1a3eec73d8f9f01060ffc3a681df03b63e543bc8f64801f14cc2f0800f09ee11d468389df07fe473c7cf40118b8e172c2e2800f9f6e436c77284fb08ee020c8e7400980c6012410e910f018a01cc29980cb2806549c3c687590202033406480092036003c2e385cb0b8a42e2007c049221e040400490bd2036444c83a80cb280647fca9380730f1a3e9c299862902ee038c007847908e642e48578161210e0e5c2c5919302163f8a007c0630092443c065940323fe0874a9380730f1a04040048fa7203607743bf8edb0106017404f86290e4605dc0719113239e213c04287a11fc65384008866c8013012488780cb2806549c039878d0efe444c2ff809f0202038c0078e771d463b7c7648ed300ba07742e792770822129c40f881b239a213c0048182801f012488780cb280647fca9380730f1a444c2ff809f0202003c7cd8411087e3dbc7d680890106173c04c86bf0bca26dc4d286890dc102660bb8f8920de066421f92a71e7d022600780492226443c06594032a4e17fcaf085fd0132077c04486bf1f120c7c83340998092443c065940300c6031410e95270c521c8c3c58f6e8113003c03980490efe443c06594032a4e17fc08085cf03be02247cd831f21090226208843f19ea4464689400f810601cc024821d23fe444c88780cb28061c8c03195270c5217fc04f817701c6017400790211ffa404423686bf082210fc92a81e303d23f34803801186321db2007c05d010601cc0249113221e027c07181dd0b9e003c33a839b0ece538408587a11fca213c00884670b16431a007c77f0092443c07191ff02ee027c88980cb2806549c2ff809900e6173c0ee815700ba020c23691c5010a213c3c08107001e1dbc3d0881b0f82407ca7081bf01123d1c79f8411094d02260249113221e032ca0195270bfe02248a7826f260e0e6c837408980e614cc024877f043a444c88780cb2806018c06295270bfe022411f94190796262a044d1ff00e614cc024910f0196500c031821d2a4e18a4391817722261dfc17987310eda05847ee820d1fc209d42da4073813e012488791ff0202038c889877f017a0174039808902f2067c76e9077203a430c04181dd07361d5423691c304de09d48a7905a82f3022403980bd00921dfc8ff9113221e032ca0195270bfe027c0bb810101c657840bc8ea31dbe3b2400081dd24ee1afc084892f238905e60448073017a027c024910f0196500c03191ff018a0874a9386290e4605dc071808302f23c9c810810908da47140f4829b200d05e60448073017a0174024877f23fe444c88780cb2806549c2ff809f02ee038c0ee80991ea63d1c79f846d087e010c3ae826f04ea453c79b409983ba020c0848099238a11b43be408980e602f4024910f23fe0404889877f20ea3b6c85b901b033e3d34998826f04ea453c82c40738092443c065940323fe031410e95270efe038c08087230c52027c2ff80bd00e6082c3068177050e3b547538ee900020eac0ee8477021205e404291c50f1e3a4c04488071dc2064c2c58ee4850f012488780cb2806018c8ff80c5043a549c3bf80e302021c8c314809f0bfe02f4039820b0cc205dc04182871e5640ac0848477238a0a6c3c14287810647fc0bb8049221e0404071911303ba0a1c83e8f4108ee251a143c08302ae47fc0d28177043a0124887810101c603143bf8063050e11dc156826f04ea453c830428783ba01748e7884f09ea1e841cd83490b8e15cc2cd8752841705dc0cf90d7204a3b8c307847703ba020c04291cf1fce140c869858b0b120f12039c469017a017404f8049221e032ca0191ff2a4e18340bb80e322261dfc118828707820afc1fe850103d6200c40291e5225e1e9c3e78843103e0f940cf8eef1d5236ec6de839b0d7e10a40ee820b05a2170c03943e58c9e18340bb80010cc25784084817902b63abc0f486bf0d4a229469242bf87821dfc02491ff2226443c07180cb2806183404f80bd050e05dc06680c91dae3b64750819f0d7e578449782be878308743bf804923fe444c88780e30196500c306809f017a0a1c2348063018a549c314872302ee03340648083054e0f040cf82bf1e4a04248e281e90536401215fc46900ba07748e7884f238a13d428187a102120afc7a443c188d2055c02e817700c61d6480a81dd239e213c28187a1214e0afe2e285c707360d22143c287033e42048008ecd20e6077404183fd0e990a1e0bb828700023a7476382bf02f10a1e2348083054e3fec79e81dd128d02f6024910f0196500c8ff95270c1a0404889877f017a)))) (q (q (ReplayFast.packedGroup 6 0x5cbc0bd89211266152c013864f00d2019c03280630342048c06b84bd0a6216b449c88a506ea0c9a06bc0270c9e24cc2a584d7105e2244a2e8938818f1b9c3778760817b12fc16740279266009cad040ad84721a3ca1a40278a66009c8b9972f2dee048c0a081c4804f14cc0b0806900ce02b405e973d03ba048ca7994610b4a0e8c2d683752e5a0e0cb7d8749004e031c8bc88a51152241c3e986070462088c4b7865512fd031e0348063137e27e432a80c0817b0a2c0bd89210a6601a4033806500c6008c00b85732e765cb4b28819306ea5bec2d681a10246054c2cf874901ae4d5405e8959018e256a05ec0d70cf21a3405e40d78e1e595205ec707017a035c4ed40bda95646941b180bc81af26fc1068a06818f08344b140ad85360a9c2ed820901b2035c0638749259e02b417342a782c2082406c80c70b765bcc16e85ab257e0e8a14dc06500c6008c00b81a129e6054c145c199007508461088932850f1a34876421191720cdc483420d8aaa01a4032865709761d842d69508841716b40c94209874e05820ffc5672b4106662b18199270907ae0b080d7018e1d241d3828b26aa0b9a0f4c4032035078e2b895a083bb15b4ad041d98b364dfa0e3c5bd28bd07060a3809e83330504238419380d2019c032832126f1060e0a396d52e6905860cc81930306243c034806700ca018c190972d2d865bdcb45916b038e26ec4f389f707c205842bc88db028e23fc0ff8e07030a3dba0b0c90f0306064ca5281992d16071c504873b00ca019c190972d2d86279c8b581230e1a0c9c1ba853322ee45840b088ff13ae0db438484bf0382209c9af90e90cf2458ca8285ad0c29071e8b5812300ca019cb7b83212e5a5b0c2998339117245840e2c915124a45ec4448829037f24744ea89188333064c0c1890f00ce0194190972d2d865bdcad08199067222e20ccc06900ca018c4dd88db13ce27dc2a283e11c6606147d441938326066403180650306259c46181a9117d06660c1890f066a24ca0c9c06500ce060c1938375121e064cb45937305f60cb4392817b037e0ccc19a88db141227dc4f3856d13ae06640e0882721d24fc434e89fe838312fc84e41bf8a6625ac4b3895f0caa21bc34e8b408333019403194ba832726ec19a89588307019c03283212e5a564cb454179830238120b0c06500c65ca40d4411f8cf61a5436241098a7252ca083cac906e22f62060c0c11c865cdc85d40f3828245ca074c2b908d50306a76843d1c6d02f605e8c9f0932328a05ec4950936329a05dc68d07a6169ca7c409f8b5213ca04dc6812889026636e86df190e032c06f84b52445025e2f6821d0c0900168588e3d219a42cc81180051f61020e04189fa81131aec3619080810707140e381c11d0901ce1bf95cc80bb3674ade8d6080930254000400987b61a34a6b400380c6012410e910f23fe031406580cd2806000c0ec863900120eccb2f874b07e5002639180c500c61a9c17983bf04a9000e10e8049221e032ca018723018a018c00486370176000a008c4010885003e85490c107fa4352001c049221e002406594030c5a52a40318049043a443c06280cb2806002431b91130c5a1a9c0078723000600449778319073e01065ae8b35066a2dfa008c0630092087488780c50196500c00486370c5a1a9c39183cf0f0d000e88983a700c6012410e910f018a032ca0180090c6e18b4353800f0e460304001400f87a25ac2001c21d0efe444c024910f0202032ca018009047e18b435386010d56018c06287230c6e1e2c137800f000600440208ee71f724cc4814404184de010432d839b0111010610e8fff01120e4c14d900880230124300823f04de47fc88780e30192032c889877f002201747ba8ead008201cc04d8773239a51d41c6900c80e710dc21d938d204500468ff8123034a012411f826f23fe05dc88780e3018a444c3bf806300220176203869b01d23e22008c0110b8e126c24a85730e96597c1e7847a8023004408493310ece3b3a008cf8f1cfe0e6c0e382112659000e10e877f2226012488780cb2806002411f862d0d4e1804355806323fe031439186370f16003c0718003035a01740398083033e15cc00885c71e5e3bfc7a1810b0ecd020e0318049043a47fc88780c50196500c39180090c6e444c31686a70f1608fc007877f034a020c3078fbf205e3bb41dc86af0632423a039c049221e0404071911323fe01cc0cf907b204a0e6c86a80898d22195c5b6407382ee069477d8f2b1e8215cc085839b0b8e464a02ec21d0efe444c024910f0196500c004823f0c5a1a9c3008063018a18dc3a5846b052500460e884071d1e19ca001c21d0092443c08080cb2806002431686a70c02018c8ff80c50e4618dc3c5800f00221c0c18c80030ce24de40cf87490b060172008c06307724f64382860f023e0172001c77f22260124887823f0d4e180435580c500c6597c1da82ff0092443c86c80c323fe05dc08080e3019a0324889877f002201cc0d29419037e000c2e385c52d29000e1378003227a020c286907b01e6422a041c4070d3641da001cfbf211e40bc776919303d2000a039c19f0ae64c943fa805d9e223c642038f148023402c0cf85730a8e4c943fa400f8092443c08080090196500c31b862d043a03148ff8063001e1a9c30080108007000c04b40118a66) (ReplayFast.packedGroup 6 0x13742fc875da5660e8a3acc7270c9e1a1c00693530d7615cc3a9819b03b11d56010864f0c1618141ec84288ea703cc343874b0442096437c94b90e9b138c3a4474b8c16181426e87010df207ba35dc2050d3e1c0435d472b8e561b7a39bc0210c9e10a421e94b88e570ce46cf46e1a3fe521430546df9442195451546d1865255dc12946c38d0e457a360c6f904b11af610885eb04251aee11086048d5f1c94179899102e209622e1c6550b862d9c59f8aad2ac62e4a355c7270ae606aa353d18522264e5212ac23704a90966196825906551a96b6786a3a8220e8203dc56300f5147e2f5851e8d3f5b4434dc09722f9170e32a8ba884b3025cb67400d8d0e008432787232bc231bc2f4805704b21a6c12c87270d0e592caf08c6f0b8618dc00680570042193c9b7914502fe51ba31bc0570bd21c8c010864f0c6e1a6e98e8691ac0a093c260463780ae17a439180210c9e58f41ed857307665284001911d002e069a2e1c2592bc231bc02b85e90e46008432783cf2c0a0b44127847884b31c9caf08c6f00ae17a434380210c9e170c31b864f0bd2578463780570d0e008412c931d075509660b687270b86193c00695e118de015cb25868707b64dbc1f683ef2bba0944001825919ce5bf49bb85178a3a06820aec5e90e4600843278cb90a2e004ca50400dabc231bc02b85e90e461a1c010864f001a057498e868985a2141a0aec15d2bc231bc02b87230d0e008432783db26de45141d994a127aa05fc18c934f04410576af08c6f00ae17a439180210c9e0f3cb02824f006a044c8b9823f02ba11449aa400dabc231bc02b85e92c961a1c010864f0b86003431bc5cb0c274c7426184368b970f6c9b7857d07da172c08e400dabc231bc02b87230d0e00843278445049e000c006931d2eee00d2006cc6f0e460084af080570c9e11142f4861307b618dc9ca815d05c2447400646378c6e19d618c94628b870084af08c6f00ae0f3c16885e90c9e1c8c9ea8cb90026170c196467386d2311a338c37102560b3a1a3c347270919b623b85968cb70cd464045cf872a174a0dcc1b90b9e0d9c1b98bde8cb33ef41934651991a0cdc54a4649967e0cdc515464389ca121431041b38b3e06cca2c424b8996092a31fc1a50352011c8814637abae12d2308c61106de0d8c58c40f78ada03da316c387074513c60d0930f09e11886262859b0223117c08885948c271aa41f886428c232cc41b28b168c1f0324b314507898a1c12260c20d086d0c969c088a882b71cec2d78707112e22648d2938721d220cc41781df0882275425f94b30982141c284815b22620c92306c169064d17961c4838b01c116c619684ed85e605d40878312898f05242d843d58b4e0f5427684eb079a114a1eac5a7098e083422983d509e5176e39196052df6131c1d993a48b9f0db40dc45cb8c7e18dc12c831d28c5170e37f85212df516e61a584f08b6b26440ca8171094116ce2de928484931a1412445b1826a00d2077c4bf01dd0ad61c28251073e080e39182b3056a080a2c9c2ff133d088e118812304450e061c096d2861b12fc095830d09ad11d616884748417082c5788371187d0826104962688931334224458797960cdc51c4583822205322a3c69702c514162af85048a5716f42954531895a0d0a161d42105864ea228ac5b12c911436a03826a83bb14340ee8c2e83c72d740f18b3488735ce41a341a383460614011c0231c7210e421f8dda8a2739240c28fbe8a1b0d8c1b78be088ab0bac147409f827616a42b681d70bc6115404f450385220a5407d82ea8a03051cb6a44fb8dfe1c0c2c344f5824e284218ac1950629134e1b883731795132607d80ae802f005c3c544a7802e1d4a250c0170eb111ee00b876c88f3005c35e4477802e134a23ac0170e9511ce00b872a80eb005c03a434b802e0d2a229c01708a511c600b85148237005c08d4255802e0952161c0170585059e00b8166821b005c086416f802e05ba233c0172a31112600b9672888b005c4f541e5802e07920bfc01702fd110e00b91d0800f005c003443d802e4f6221dc01712b90e9600b83a4886f005cb594429802e4c32200c01711c10fae00b959c87d3005cb8c43e5802e50921ccc01707310f2e00b90348783005c75843ab802e5bb21cbc01716d10d5600b90c48427005c1094349802e5a9a168c0172cbd0afe00b8cf08573005c9b042ad802e4e5a153c01726790a6e00b91528517005c8924211802e43ea070c01701c100d600b8034841b005c26441278256049c523420b86d20db4569420986d25a220ffd5d90b2d07e6982859283d70bcc0cb41e3866628820eec36506c62f2a0e2d1712cca45ca0dfc73b170106be19b8a76833316e42d94193a8b6058a0bdc68d22310586344911881b3093cb3f40d7ab76195c9f3809a8077043c0ba4027ad5a05d2011c1af1bb1005e01394b1002e1c7c01340178076009c0f18023002e1cd42b58151125a22e201dc0272962144c105803a80d3100c81e40678bce563a032c1811bf5018e1558610804f019c01388b900ca018c108972f0af601f2033c02711720194031821125c25cbc03e81eb0b4215e2013c933004e193c034892100ce247429f87130e5a2224414973d024606fc0a0803a80d3009c327893300ce5cf409195a10a66077448e81f91231019e0ff81991232)) (q (ReplayFast.packedGroup 6 0x28e2004c64f2c8617a4302868d228a1c8c1dd94850766072cb0280092c06037c06680dd229e0144173817504f2062458f8a41147a12642ec415b82b617a401081a784264b820adc5e90e4600840ad933f230e069c26181f300ae10da0f9c0210c9e180c3a385b8834f04740ad91ff0016587424087230e4e193c2be81a72a4e52844368251054a4c5c29482e7066a0c7c0f941a782b6461c99f85e90e46008432781a70c02015c11084370026148419041a7834e17a417d9462834f0fc40ad91870bd2193cbbc84350c061d1c08e933f0042132c1d5845f009e5ae20adc5e90042193cb21815b07a20a1417e86e482b704743279643290a17a4302868d09021c8c00587270afa50740ad9527294221b498b8251229e0b9ca0782790b0d056e1f885e90c9e1c8c005815b2aea19d4322415b8c9e590c2f486050d1a0fbc1ed80512bb2047439183bb19721d1c632815b0a42030a0adc1d708bd0476391800b0e4e0084327811d0796180424586ab01be033417391d502b60bcc11b823d04aa5b841df820d2942557c2b996bb034e0c7c0d441a78746402c5ae415b8796193c24585e90e46461cb02824f047e466c1e5864f0016047424586ab019a475439185e9230e581490f80df05ce4d2434687270ae61abcaaf8177034e0c7c1d0815a8d5f0c740d346ab8e46072c8c381eb0d5d122e1e585e90e46008432782130d5603341f891d52942487c24546ab801617a432786ab2d2255d462746ab879617a40108213243e000c24543cb823a1d1c391800b0c9e590c1e583b7076a0ecc152858e8797008408e864f2c861c8c1e585e92c0a093c37286df019a4c3c35546e58bd20f6426046ab8d1a5c54355415b86ae1844394815a8dbf193cb21872300160f2c0e583b30d5f549ca5082510d650f2e32796430e46002c1e583b70c6f0ecc152937a839717a4391960507e609440e543cb8c9e590c2f48021197218dc00482d1079518de327964300aa012c245c16d034104762f487230042193ca6b860300ae047404b823f05e60ee412a40978bd21c8c04b80d90916528208ec64f29ae17a430180570e46002c39386df023a18dc8bb823f230e1aba08ec0210c9e1b948c3811d2aea4dda372c05707551b7e32794d70bd2180c02b87230e4e00841e983cf05a21b7cb028573049e0a2c01a46df8042193ca6b85e90c06015c1e786df099e10da36fc0210c9e17a430194d700ae0f3c168816d0e4600d404b832c80bb155402e46d1847e025c8be96048903002c240864f0bd25d3411d868f0c06544c391802109660f3c360c2d108f1120600586c088fb11f424095268d8317a439180210c9e12cc346977929ae0f3c3608211022645ca360c4b30d1a535c2f4977900ae08fc06c93172c11170eab885c28d7709ec3e2882c8d4f114c6ef401b80360f6435387548d5f025cb0246a78c9e4c7401086030dfe1be42dc469f8b324e62005c00b0c1b1a1c9b344b1896212ac96e45c394960ce462145278dd61c446968d6a82b71c9cae688610cee0994aaa815b17ae19f437444e982e207ba26ec5ed04a600f21c5c16907160c9a239c73f19550ebe631868517a10afe1c3860c8517059419680030133044c0d3400d8e4a5c1a005c00b001a1cac04c80f3001600346b2425996120a4a04cc00d00161cac361800b001a1c9c01082590516059404c86f90bd610a4343864f26de008415f964106960eba15fd7150d750266343864f0c0a1c9cb25800d0d86002c9b7825905160afc11c95f3256602648058d9e81331a1c32792d301310afe32794b90d0e1814af9936f0a3a06ac88985c316ba4acc805428b8e4e003400586870c9e096435294b90c0a06a488991850dc90966b2586870c9e15cc0b6869f0d4a0bfc17d82f30c0a18f412c8c4f21b247540d0425980060682005c6870042193c005931d04b24b848b981350421096600686c305161b7c12c800b09ba4d4c32782bf08e6043c9c244738bda1be4380868700421d5421e8472857f1a1c3028221267e519415f817489bb1a1c32786e103121a9427494b8857f0374b2e922880170a2c361964b26a6149cb1e9145057e015c0a6800a857f1b0c29391452c7a193cb25800d05161b7c12c84dd0d0e4dbc30287010df217ac3688383070e4c6c15f45278c9e592c00686c305161b7c12c84dd0d0e4dbc30196410e021be42f585ed0da20e0c1c385270d5e13b2293d31b0df24d4c99f82bf82ea149c01085970b820afa26ec6870dc20624352814f29720bcc8a2899084b30a2c00687270afa15ec39286870c9e4d4c12c81710e9a11ce343864f00421d54301919b0851096612c874b05e60882145c75309ba193c343964b001a1b0c14581650d821d5423986a703551d4eb25800d0d861374145868702ca1b043aa84730bf213843ae44738c9e4c7401086030dfe17b423946c182ca193c343802126de1b0409084290eb91b06343864f26de4d4c3609187044a1d4c95e94b88ea7008437c83af875e06aa360c6870c16232428e86bb809606aa145c6870c9e0a2c35294b9034a13a627487488d4b1c04360428b8c9e1a1c9a986bb00424dbc3a9812125c245cc096823708521a949c6832707060e1c0de85970c1e58d414547538ea6182c464851d0096069a3a9c225034913763278687001a4d4c35d87270ae61d4c0b287550eb2) (q (ReplayFast.packedGroup 6 0x56638181588ef71dec568451f8bd2147a101c2b104050aee2b682ba8d23087440c42b986a60ae231bc3650d2103662f880d882c312b40b0442b8b3a10aa1bec03106f90d4e2f5863681d30d4c0744793837e4aa2180c54b0601111639284448f230bcc4c8466f8cf619ba1d6c3c907591e3e38395fa8f1b13144cd435585e65b42033c71900cd050e1aa81428f17125c871478980aa4b023c3c78706e60d94575478797d20d9c56342858bd20a12280c1470a0259e2321cbf306e62bd222cd12708b11886310843501ba055432144e18e0a0ee427097148f075a1c6be934c80bb1c9c02e476b81a21daa1a4c3491a1e14e468243498a86153c6ae415985ee131c0ac83488f03418c940904e8caf1cfc39e86571b7e2bac04a8ca48ceb19d454f837316311766b0f836f06d22c6a044c0890bb11df62d2968d264919ce3398bf7188d1dee130840e8d271a4ca1c401b84c2006c61c836517b10d861b08c9b18950d861b0836918711de63bc8aed06ca2b223bcc36706e62faa18ac237062906ce06481b285db0a24176474b8e962ad41b28ace87e31cec1f847778cf623da3bac69723f91dceae2837106d22bea087c1ab021e06a23b8d55b2aad0d462f383508edf3c1c7438e991f891db63b68ac506ce2f9a3b6c37306ca2ba23b3c73d2cfa152c6cd46af8d5e2a841b58a9a8ebb1d741b8836f15351d8e552867d155d1d7654e8373162d1d661b98bee8ea70554189474f97ba4eda0a1c311062e050c1a4440f92ee103cb498bc8862b0bdc18a474b86e60d9c5e3472b8cfe2e2212cc25905211ca631093848dd31ba4600867d18051ba633f868519e51b96372836b06d22f62372cbfb06de312a370cf0529b238942098e308dbf0d2426383128da30f1cb2144d389a6347c33f8c0489a719ec3418c0288fb134c55d836f15a5041e083847d06e62b7a360c6ef09a91abe1b9836d16351aaeb5e8b2e8d4f0cd45eb430d86e20c32348c37306de2b3a33ac36706ca2a6a322c4670c89195e39f873d17d11956a6e8a72808b01140eb4637879e5de21e5d4170795184e089814c8a4b14945a045db8bd252841d9960483e7130c01085e906be32e4b6181f28b97333c58f867d17f116e639f873d193107be38081ee82b7056c6d0867d1a85133e267800c83e707cc2c3c3d10dc907ce2f4864f2c86180cba881f289530f4cbbc447d860a0dbc08341fb835a07ea1f2d4630bda0f9212ac4770b1d094617d93c083972a5c33f8a4082bb2f541b28373186a098456d415b8cf61a046a0411d86de0d8c1b88be704c22b1204bc73b0e7a36b200dc36f06c6041c1308bea80170ecc2504009801605740058009023a0954010801b05e6056a00dc00b023a002412a85b901e615b400d868f0bd2168432782510bb6180490f84f280371684010864f263a006c0e58097041a1a9a12ac0210986157c1ee815d274a17a41e883aa823b002c0ae85e90e460954970823705e6008408e42b5a7422eec3a74255801609540ae428b870a0c9a12ac00b2c3a161c23e82550d1e461c3a3800b2c3a00243279699074e0ad417380cd02065dac0e5425588fa193c2f4860300ae1c8c2e5951304aa0f6c1d994a10006002cb0e800905165a641d1831f03410a2eb42851c84ab008402b83cf05a21c8c01a85e90012002c327828b0ace0f3c2d1872304aa072c25485de8b9717a430180570e46461c11086d088fb11f400585b9ac3a161e19b9633144111f632785e92e9a0024005961d08fa5a6415a83a707460b9c066931701fe1c8c29481a125660c7c27d447da9ae1a343a396430e465c541d99527054a4c5c2ef847d277514a62b389f08013002c004815c89bb5de424080ba8917036c06482e689031be438086ff03de043c0ba80db03ea13721f8c73d177d0f2e12982b105210eee3888c2084f3439c595415d82ba1c9cb4b415d8cae19545da40178b92261a004c5e90042193c004868f2a26180c00b931d0dc9005e0ae864f0bd2002434786032e9e1204391800b0e4e15cc00b86e104f20f3cae783b30772549ca50886d063a1a4c0c48a6b14ee299c5368a73093247f213cc64f001217a4ba6823b2a261c8c01086c0802f1c9c0ae85730012193c2f4974d04761a3c30195130e46008413c83b32942000c00b81a884f31c9c0ae85730c9e17a4004974d0476544c391802104f10576004864f0bd25d3411d868f0042184c004864f0bd25d3411d868f0c06544c393802102ba172c1d0c3cf08e905760b680090c9e17a4ba6823b2a261c8c010815d09420fbc13cc03505a20a2a12ad2a50549057632785e900125d34391802104761a3c301800b2a2632e40ae80350e0618da0adc251046e08f410693d48013002417985e90e4600849708237023b08f423c4009823a056c393857b0bd21c8c010864f001209448c39605049e487c37286030e8e13ca128c5e90e460084327964307b20f443484009801604740ad85e90e46193c00491ff267e461c9f19605049e094411f80570c061aac06680dd05ce05d4005961d0e4e19e419a914f0af6062412a832b06ea09e4308836f277a28da13cc7070e525b748d28a270b5e28a212ac72706320e84a374009823a056c18187270af61204005864f2c8617a4302868d228a1c8c1dd94850012549ca50886d262e5c2c128914f05ce503c0ba82790312) (ReplayFast.packedGroup 6 0x5a0437d86fd0626048c096819b074610ec1d383750566207c17387d70c1e163c2ce83db075200143298bb2800b393400290b1085a20343ed8340838b17fc02dc53300aa016c3938573074e0e8c159837504720b9c08180090c2a16b44528bbe80b714cc02a823900b62c4c6c58d6f22fe309425f83a306e61fac3f8405b80b601542b8915b0e661bf4189812307460e9c1ba82b305ce207c3ef80cd07f2030202dc33d00b505ee1c18cad0f0e0dfcaea934c80b7015402d8d21037e2c1468f8d0919fe12fc3848239180609fc41581c480b7015411c805b1b562c4c6b78573184a0e9c8f6882102f6352c24b83c9012a3b5202dc5fd0eb61f4c1d3405580b61afc02a4315a1523924b5d84152dca4352107c3db09660ecc4364055a5c2016c18a823908ae17e410780550e4e016c2bc8229001211ac3fe826b0d5a5a0483190df0dc219ac4368c27219d115e11e820f00aa1c9c02d8579045200248b982f3029a00c408a93d508ad11ae8b981210b06319a22bc6ad07ee437cb5d86e0855301bc34782a90e910be6a598c1c85535c3c02884570c4e02ac97780cb08d5083e02a805b0e4e20ea101d429041d016e02d8203041f0c5c09e8840840750a402dd2e100aa0be4107805a83bf1de43c1405b8472016c087c3a7050e201430b405b8472043c0d48009047a08dc0bb8727071e0c14aaf8e49205e18c486a872f073e423c8f6820303be3bb4a0886ad209e437c154846d00b51cbe8a0831f0f0118c6259941f0421185e2cc85e28aff199c391823d046e17dc0d5830f0472209c158882305cd0be611c805507461fc409683a705660b9c062857f0422302c11e8533046e00249dc820306f208e417c457f80aa0cf639385730bfa4d9a17cc73d0cea4d32107c23900aa1c9c1d383a305660b9c333823d0fe204b40628429061e08dc3918478815b0dfc5cd40558c6202b418883170e02083c96080550c0d083e056831706220bdc17c87010e0644ac318813d0c0e50d41e08747022102b639780ad0af2032435f807d1461032617987ec815b18c439780ad047a20f42e383a7074650a48f682b30fe20b9c09680c501920334071810308522114358820f033654ac2f1857f2565083e12d8177071e0c149dc833d0ea61f643ed87dd0c2e1e143d28769041e202c9658eae908b18c41d383a328521fc4096823d046e080a41ed4290e5e15ccaaf8631047a08dc0568177071e0c1408781a9108a0e7c8a0832324fa20f4a508bc116fe1fe43c04845821e08f411b8177071e0c148f6833d0fba1da4101825b0d5a3bbc8188e4b0072484a101c0ad0e46080c41e82e7262e549a421c317008e2106929910e8c634b8431883a68c5f18bc41fc3bf2252065a41ec2f303d60efc894483b8cce17a43fe46318e5e18c44138666905b34346818d2927623452413c23905e61c8c9ea832905660b9c062816e8c6308f411b82390cce17a4158863105ce0bcc411c0c508f1208611c922d05660e8a397c72f295110ee11b843a903f0acc2598103084e0b9a1fec3fd1c251cbe330872e903b269c4d789ab275627021fece0f07fa38423f8c31306360682397c72f0b620e8a397c72f22e11f4ea6d82390bfe0e8c15982e7019a1fc4397c72f0fa501a60348415081240ea034c0692081206e75a84151d65206670c8e4b0cd638ea3f8c7f107f202da3fbce1f07fa3882370d25b0fed03b6076820e81831b840604185830a204c6f8417982f237c2409c41508063e9a408c05500ae0c5a3e8c7d10b2d203e71e8e1b0cd6393a405cded237237f2404c49b0fdd201ea7594e4900b040c9814803a19242cc335905c879b1a5c122415989ce0f340ac45458a8a155c29e8a8e8a8b2a4c2a28d7e9003096c35686670ff2437a35fd20123fe0c5a044c08921be41fc35f90d48fff037c066943c8b634b84179871f070a0e1ca0185b08ffb45cc3c8872302251fe63298bb68fef346c69347f3892a353a3f8c5bb074d1fbeb2b86cc8fdb0c441898053223518e631c832c8fd7048c0798d6f2c9a0b3a3f2c73f06ce0b3a3f1c7e31a1233fc29a8d108fc71f8cac285371af51f8eab48d5e8fbf342467f8d23275634423ebcd971b1235b49d58dac8fa74b848b982f3046e066c1d196cf06591f469e483c48f131e2418b47cf9a32348a295c6292d9d0176ade805c83b31c942b3816d0a55017602e8d00828b0f640a281d88c3f32cca248cc689ef179c34e954f09ee187a3e6d3d708ce10da3e5c7110e2633723d8c7130a7e4d322acc7b10ab2154c66947c987261b1a3e3c8c129ee4dac097813f0851129e25395b885430f240df416389321a040b1835b2a8a1b3454682a103c246b2253c23b094d1f16047808b05291d4e98987528f831dec9a647bf8d1e5cc23dec68f294d1eee3dd854f0a8631c23ddcc550a72314a3dccd590a86340214bc77f26220a5a3dbc8c12ee20f523dac69701351e5e39e879684230d4c10882b881af1a5c06b47b38d1a5344b9f415982b20c4a3d8ca5b0a96297a3d4c68d079e0dea3d3d4d10c151e8e14a95d3052d0bd618a82f5225645acaf7823d0b051a2e33e8b1e85bf1a2c06582df08d711ac14847a196c227545b14447812a125c223479f8cfe05aa08fc49b023d1e6e33e8cca89eb1a540b14127824e13d4569479986da0dac55f47978cfe5dba3cac67d1579))))) (q (q (q (ReplayFast.packedGroup 6 0x52623f84b6828f1444aec83e2810b037c06682e6808721b49508043010a108c20b841d1c51050eb5d94eb29de201a09ccb7f16f22dc45be86750761043e11b85e9021d021e7478de108063a34000808703863c3a087c893089200d205bc415081241ba043cf2508063c9a021c085008610642088e42808738bc20f90a28073199c3024017802e125424d8b8a802f2eb424b8b86800b0014a158016800b005c00281392401005e0028017010e0e8cad585b0802f005c0028039284216941d380870af2051c0c181d710225a140ac828c807315cc079857a802f001400b8739043217f4a5340178292001401c80170b560b0c1e78a030285005e0218039000a06040a48501045245149708057047218041ed936f2d0a00b4259820f02fe005c03e8655021d005e00b8174808700e42ff92e08073010c0a480050382060411482c322e604c43188085024620b40048038808700140e0818104520524327819725c245cc09082f3046e04c4333862f016e00140c0814907460dd41c384ed00fa010c53a4197800a0b0c0028149244212ca0c0c1390355021604281810826105472441819c7e106c86a41799a4a33dc24c8d148293592c00240878272021a087d0d501eb29cc533849914d903b615a8bbb0d322eca021ca7114e6562453b4005800a03cc35f804281b30364548849714f1039621980e08087010c97040539be2204c0724043800a010c7e180528087010c00280530b4203b2021c00500864e72055cb8d034628c2021c10f000a014c2d096d709be15ac07a830f0b8e02ac9ea8043278e449c1f140438d5a03044aa81492d2e43248568ef11c9e11a4021843f2911052672290dd1dd20024a92865c822b463435140ab81560e9c1d1810305660b9a087c00500a616842fe874881eb47b41d3405380a64b82075c4eb0e8e1822074d4f502f20604072cdf51be5014e02995b50009014e075800501d20394333805300ae08dc1e888310dbd014e079805302920c3c11b848122921bec106975301a2500a074c0eb000a03a439c40ed8c021d22075c00501e615eca5480e98bfa5cc2064c0c9033103961d380ab000a039c0728057046e0f4436f40e7818a034417340e581ca4e7400240e5800a03ccad5857a8157001411c868f06220bdc895970f01560a44074839e81570c4418b81490e024dac05540d9892a126c53e40c986061512029d6d509dd008e716950b1c690016002805300460362042d0a9213e1084715402380a6008c00283a70f121b5c9c54053804647fc029405b80521e42029d173000a008c0918053074e03249a9830f029a00c417a805b022a0014011935527aa1204a5c859d2e2d016e16282310db617fc332865f0af20fdc03e80b714e229ac5348a3914ea021452a40238406008c002805b01b30c44380821a80b7016c043c7f10745016e187812d00a6048c118802302ee00141c79353074e0e8c8a082c505c20b640728739035217249dc80d901ce557c02d931f2d9612342f0405b8e72557c04396e500b5021ebb685e280b7016caaf84b108860084401880f081a021a073c323060a1cbc11b873681b30c8c18f82d905c2039c06c86d50c2d039e191831f06ea03ac06c86a901ce4b74436881c81b3191c06c883e81d71b54b84864681cf580c31d83be81cb00141d380e50046039c07586cf26cd03ae34386dc81cf1b64a8240e58ae652a4011c20325c20e9c011917280bf1c142f5834a8047008c02f408796f62c745ba8b7316962dfc042c6bb13a9017e08781230c9e00e65ba8b73170226845bf4023800a17fc0f386db0da61b5c08782a90e9247b4893845b061e048c00282dd05b24d240bb86b9071e0c1415f93bd0ea600e40cd83a306ea0c8c0cb85990912557c02f80e51032008c0e98d2e80bf385481f8ff1208e41141a2904c8073449c0438177071e0cb439183f9035211942b985c70072039402f8619038a039c13f8ded1bfa3824075808481cf18646ea8dd31ba2377407a808481cb4a0419d87dd0ed24b2c75d84151d7d00e601c8e011bae37bc6ff80e70c9500e630d881b00723fb420a8fee8073039401c80ed0f4a1eac8e68825055646e40e18f791efa3dfc9f08f7a85573f647ed8fd7223d0aa600286db021e17fc05b860d0ae509fe07391a6838b0a8c1558e1c821f19940024069a852210a002c005108650a4002405b9aae362cac38d6e80ab01a41fe4005a5c2015402d8a85000a043c39c827f038a28b213fc00917790716064851282f72a5c3418a3e821f09fc02d86670bee1ff202dc00500b6043c970817b00aa1f8c13f800522e604b415486ad0c620c4c00481c521be5a0443687ce862736ac4008d20855345cc096812300aa0bcc090817b000a1f8c02d8723046e17a431893d5107e12f423d886d22862c1467f84d30fca32820bdc00504fe016c33385f7047a08dc32780550fc60bcc39193d5097a11ec8a18787195a05ec2bf839e82f745cc09183750fae0aa46b78fd302f50aa626b82cf105e1a0c8bf88912a7a306a13fc00522e1074e0e98d3d1a9a4eac69b405b8472016a0e2c6ad21be0c543e74005800a15e4a5480050af219841d180050b6215e2002c00525c1016e18882f70e021bf489582a8800b01545bd805b0c0200149b38572800b08e40e2805b102205dc02a838f060a1c9c2b8915b0e66) (ReplayFast.packedGroup 6 0x10fc1d3963d077615f48a292e10a3a10ec16c825325c209ac264800908420e1c0de836688434b841358009064e4c6c1b3cea506e610841b343bb878e4b8421d826b001232b422a8c0b0775115621f92e10a3a0e9c39382e1261e11260d58945034110fe1e3860d087d111ebbe8df90b2110fe60583a708764b8413584c900121c9c333865704d110ee1d38727277a3524b1e85ed061d10ce1ec83d10e4617a4344433184c61302135c74b0c6e0dc42f742698e0e0dfc44c934d105e1bac26a8b9a845f0bf4117422b8e46465c8a7826b04d243dc286822b01be3c7c198852109f510b639182fb07064ef4633914f2eca0cc2211ccad07f910865eb867f2b210f76383813e81ab15b4394400da8660f74261855f01aa00340a5403f84c200fc00d419f833e011220fc3371669107600e802f2c7a059a20dc6670f4e0144464441987065b6a17bccad06f20bdc31b934c87fb1c1c17b83fd0c6e48321ddc37f0a4e4d3217bc4190776117417b876d03ba126cb22441988c20dfc61543bb86fe0eec9a644178d4a1812209c37926991046ab296db065110360b685670a3d071e2cc81c68753159c1d444058a8636021ffc78d01c907de0fb84e487fb5174a338650876314cc1d843bf8a665074aaf851d2e890ec6a0e89f12abd0ea60b681a4873331f463c8c712a7e31ca1b9c37f2db90576b86811d8aa6153c510403f807e0d8c1b78be5023a2fa427a8be2807f2d0401f837309ea05721bbcc13183e2fa41b1816a86e72f341b28c30807f00fc5e9435b86b62f643428c6a86db2dcc2a18b8e86cf1e54563435988fa153c1ac435b8d021a0c5e6424796462e141238aa8827f1d8c09f868b165104fe3a082470e5503fe2d080ff00fe4c3c887856d027e13ca1acc35906e20dbc55f4359979e0dcc56b435588fa15541aa8ac306de2b621aac37306e22f4a1a5c70710ca0dfc39e8d4c868b20a440a870710ca0dfc37781bf09aa306458684471a690cf63fa80e485f3315c2aa962884ff09fc19e94b305f10d06b3083350f750be617c8d38863f135413f837f063d0cf634184db29662b040958bd086771b0443242f984fe1a1417c424da82e0934281431f99b635d460c8d350f16341218bc24f045e4dc454c816926b90c565168a19145628bc0c38a1c86271ba42a78c68862326345b0430f8c0e18243438666860b5afc5b742f785ee1d6457742f786ca0d9c56642f58b321642176c54118450b4e6998095182d0426ac68108839728944ea8a2682f7072c33d817a856f1c4c15b4155821e0554167934d0e26273215ac42908f10ace01088f111f223ec47a88e30e221e7a155c08f011603140688454827b04b409e80348553476c007428f96462754590404f809e0bb213fc27f1a621a1460a427f8d061a04603424b96322d543cb8a9e843b2d5c5a88b5516a613d45a6421b8436289a0b1ca15116e058c509421b8a72289210cc5d5117903d607a8c0f0d0230a20c9c19306b5083e05b839b038508162b59170816f388c05b87f6840740cc694415593d2276408780bc822310cc24740dd822210d4b2480dd02aa16420b0c49b092e2c1a07ac6850d06353a06cc0d901e905361e884c68153058405480fb029907fe004934c838b00240e241e98cb20d620f3d6fd26e9074e3dc85390a9e342a0e2d34d0e221c4c3e5833915150536a3f8622802305345fe814d0021070ea7a94df082a07a2053c0a700b1070629992e90191068e1c983951c063ff42018ffa80cb068c0c880648347406481084031c19066606580cd0d69065e39d923880230db4565400f801e57940cb90a3080a4262007c00f0022427c2039094832f10441ff90ba830b5dcc14841838e021c0c89387d107ed060628881fe82f334fc0bc41598f32190a0a6c37306d62c0209ac73b0ecd0466215859d1fea00d2087c8eb13b227cc29a89e8821b1c5416940e5ac5e1642034c24b01ca0e6202fd1c9051d0016034805f2c964b8411c805f22e604c400292e102321af202fc3a700be001408685290e4a0bcc090917325c2184c3f6832d0bd25042086c55f0b42141408695950e9103a60c280e8821b157c2d0815880bf001402f916d0e3a460c399917302420bcc0ca86130fda5c0c295832c80bf4b8411c8005024245cc970810d021e1c94179899d0332130c09a88c100bd043e08686c305e604849708005021e046607383a6822b02142dd410d800a4b848b9812105e61c94086916d230652a430987ed065a18a408a410d800a1c94179812122e64b8408683bf029a04644ce96c70afa184c3f68f50823300148b98121021a0534179872503020464265864083030bcc30987ed0c7105361799465026a0dda086c12122e64b84002810d133a0534970800522e604d441886bc821b001439282f3024245cc970810d096659b40c080f326ee046409692ef0706087401a8021030603040df89bd12e223b44dc89c1135e269c1b38f230e1e05aa0c1c2f3000a04848b98181023218a4a314181829a0bcc142414d829a00a40cb410d821a4b14002410d800a0e9c17092e122e60484179872503024bbc0c1810d033315f43f6851f0c2504360868204832f0bcc2be85b4830700ac01487912bc20d520c0c72505e6130ca32813500be034c34385f7050a12d4914417f8d5a2554b4b90de82b3178c2ee8103259e)) (q (ReplayFast.packedGroup 6 0x6ca0efc727191106260b687250d0e058c0c481490c11062602e92e100121c9c1e395cd031251741ee888882c7017497080090c1a058c392816d038d058e1a0816306f2302c56881d38e5a22249a6834b054259f20e6c72700e50706206830e83670de4396888915a21c9c33b88612b9a0f7439d816a83131c9c568867710c2573439d8300830f0174970943082c70d041bc872d111e1d7c444882915a20c7c377827f2699042639388612aaa0424ae640698a4a0cdc034415d830e2efa0a4c6ff03dd051e45981628273302c1358864826b056c33d86812af63532099d591168101ae30483cb007901a633d868114f5017601f85330e4e0e9c034964b00d6017434782db0f4e4c3c17183b080bb00fc29983a700d21c9cb25806b0012302c02e85a903be156c18181c10e4a4db41ec83d102660b4421484e080bb1c9c02e95c112ea33ba035c2af02924ea2034c3a7007e4b8439380690d1e0b7416d87a726724c3c09a83bf075201ac4748667070604e209ac0690d1e4e9c1d3806905ba1c9c347834d0f4d01a6034803f0a6604d417b8729270a4e741da862081d7130c9b1840b02da5b1c28f83d101d504d601f8135028e4b841aa8069074e0b14299800902ba06240e6873b036604145be8555175906260b681890a3e57a20aed5b500d104d603483a70b4200fc2998fc3100a178a034c03f25c20574970803f06b20c4c1d382c50a66002439381d32b82557c09a8cef02da147c082805d0d0e0b8403441d3807e4b841d381290692355c1ac8313001208b4637897503a508b601f83a702520d246ab93b9195a0b14004822d03a6041634b8104845b00fc29983a727721a1cb7a82e105b2094c15f85990bc61b6c31f844326de059422f41df82765d7c07341cf898a166c1ff41cd839a14fc2aa8d0e839b101468b41b3abee2eaa0c6c4c50b360cf428341898816576439441479812155437441178cf625d2034c609261e0efa01fc117007e0b8c03441458cce105a035c68f05aa0a541d486672b8d01a6393811700d200fc03583a681cf16a4b07406bac9602140738145036606241e887a7051a592c07380850366062426283d100d60df40a284290b5213ac0a396cd061e1c8c0ea858b25620e8a0c4c14505a20f9413b40a3845e161a034c117007e16a49cc8117074e592c402803f04e64b8400496dd28c216b490588a4807f1c9c08b964b074e4b8401f868f05b60b543d3930f2c7a45149d981df2e1e022c051938f07b60edc0e684490afa12cc03496952a36062406c8e3f206e06347ab41cd839e07342ca41dfaece045a09cc03d2e9900fe08b964b18160e9c16292e1001200fc0ef837f02725b720efc261195a006c3a782670e1e2d041b783768273045c01f8261195a00241d382c52c96302c3838881269a0dfc0ef875f06e500fe1d38727022e592c40285a50bc65184116803f074e045cb258805277251842d692e100120e8c1ba88a50e9e0aca01fc727022e592c60583a725c200240738667083a35249de8cad027200fc1bf934d06f2077cb6e403f8e9e594c01f4139874e1c9c08b964b100a16942f19461027208b62de857882730e9c39381172c962014a3085ad01ce199c20e8d49277a32b460592e100120e8c1ba88a50e9e08b208bc3a7022e17a409c82db00de4ce41b383a98d1e0a5404785e900de1c8cabf83d10d110d9e09c868f022e17a403783a7069b0b6c99c829505aa58f49dc826c8273045c1d3842d25c209ac6378c0b058a00243838cad02720d9c440934d06fe1d7c1b980e7069a5b721b9c7132d0e34ec2c08d80869b17a420584c30ac60fbc07583d9086d09ce13980f70293040c0a44139822e10b465692e104d631bc60583a7058a00241bf8367269a1c4c09c837303bf0024656934d0dda1bac1bf870701ce02141a641398e0e04e40ef434d82da32b41d18375070a0e1cbc781a102460b3c60c8cab069a35c21b3c00925c2045c6378c0b085a09ac1bf96dd056732b46378c0b074e0024116c37f058a1c1c094934d0e265a1c09ccd3b2eb6343a094c16d0752159c88881a8822f0e9c393812902721a3c16e82db05aa1e9c333933907b25d34a8982950df209b40478117085104e61168c0b027204a497080090566108c17bc2fb070631940f486f928c90ace09c92e1025200340f48cad04d60de41168c0b03fd07a617d8383277a453c0f44139a5c20e9c0948139058a00241168c0b056609ac65682f706fe4d349b187110b5a365468e88091b4d0ace17d8383277a4da46a4914f00660afc04282778b8a10d41f1422dab6a04a209cc27301ee4ee4081847f096e08b406a4129874e1c9c094868f05ba0b5420d8667052a23a4ba695c70df25832094d2e1001210ec65683f502720ff400492e1074e132421d96e906ce0fd439381390afa04a40a78cad04d61a1cb7a82e10c123bac03f87010df25cac02c931b1d4a0acc15a8171077504a60a7906320723bb47ae827702510fd609c92e1087609ac1d382c500121c1c65683f518160dfc9a688810e22351c3af8d950b02369a1fac43b06ce4b8400486872dea182438096d107770de43968889195a09ac1ee934c82730e9c21d83670c1a0e8c1c28387195a1c9c18780e70cce021440285eb2f1e0fd4060813886cf10ec9708009087e32b41dd836707fb302c1fe43678e4e) (q (ReplayFast.packedGroup 6 0x16bc39d96012bb50b762a88b0a85b71cec850406790a2019a16bc495228d0b062a484bf0b5e45d215dc7c92af503962cd80e482f305e46ce87f31a49080e1018da881cb131407242b380120e9c1d18375070a0e1cb6e81032cf62292157cb17066e2862155ca4d149e5514524428f851e2c840958a9a85432cac59282a11645040e08180e109560b9a150c713097507fe387873b03fd09ce19c81ca84c3093c8be425586da14e4bae42518f9a119c18b413b866a2d0cb0b8b16808b168409d80450575093628582412ce104063bf91d50202118a117c593006908b61798029019e1dac8e941fda31a0cb20fac70f0e262e9a0f9ca2f066e2d0a0f3c17103ce56620d4c169035107be0b481a083bf037c160958a81870e3406141c197222e5c5c781c1170505765dc815d16b507361f990fd091251820e3c5790a6107062d7954480df157c0ec85bd00dd06de0fe91ca825304a41d341b3ae1a14e42a98a26830f4c249cd81c682cf00c426741638be208ba0adc3d309b904d6340943e820f121428a40ef8bd21a9206bc53b01dd006e00d810681471c840f9409b890e2e32038c71705d101be2cd8439270901a65d089a1172900e634c809a801b4b8402e800d18de002c243961b0e4e51bc15585e92e9a01bc00495cd0e1e01a4abf83d100720b441328071014655542a1945d111e1d7c3da836104a1028e205863322f901a602e800d00164b8439395cd0d1e586ca3785e900de0f1c00488610a9e0424a2e816d11120a5c41494bb09b500e62f4806f07a255fc19880a280174b8402e800d001609fc6378c0b2c361c9c004803900d215542a186772aaa10cc2824069881e073201cc00d00161c8c2f482fb0a0d005641884c5273a0d7c2c3400b80ba4b84393946f00ba003497087272b9a09942438c6f181617a400480150a660d040ef800b02da182431f85b6802b1c3c12886e501ae0822006c00d002a0b8c0c38015001a459c02e92e100121c9c132873d013e1dec0344015802a017497081ef002a00e402e92e10e4e0d040e081de802b0174970872728de00e40068727002a592c34787a6802b058c970805d007207d4004872710c20994333827f061e1cf420e87012da206ccaaa84bf0f821c9c3d3800d25c2017413f8667061e1be40a4816502ce04dc3a381d70e025b44aaa81570dfe002415b85ad28c200542c7400b8682002c0ef4039801a1ef4970805d03ea0f1c006800902c600e43bd826103be04d49a687110542335463a403980720d0400581ee807306dc207813503ea0f1c01c800b02b5082e1e08254801758f42b3816d13e206940259715005a002a0f7c22d0b8506deb1e82fb036d058eb25800c82b706cc9a640398b8600e41504105849a0f2a006c05d25c21c9c006946e80731c9c4b6835b0d022982006c03900ba4b840ad800d00e2041209acc37066a16e2082d2e1001203ac0d9829103dd003602e815b25c200e40068009055e04d4082807115ba18943b9827315c6082c24b869d0bce584433785ad084a0f8a09ac73b0e7a058a082c07103661c1c440889710aa1d7c8748135066a2d04641810518be150c6424105820a0e4c9d04135998604d465b8cbd09ee32ea157c05d02b64b840388039001a06cc00481ef8e5a2224443885f21d207bc128d34d06fe1cf46768c9082b700e402e92e1001203ac128815b04ed01a639382652aaa19dc03487b084ef1dc41488cad04ed0a46870833505f1056e393803901d6094402e92e10012087c2d682652aaa19dcae6873d0a7e43ac0ad869d0ee6104a13fc39d122509de0d9934d02b706cc393872d111e0994ae688550cfa120c0ad42519f8600e20fac6a70b95074e389871113c5062679189c682c736342a18d2282b719f430f827681d7158c075400d8b42502c00641358a86338466e8cc504fe25e2034c67d090d00e6970805d10c200e4aaa84bf0e4e09941a080090e0e5734a2e8889110e20a442f90e9031207bcbba84828073058c970805d00121c9c38380690ee232b40ad807110ca222409a81df03a600e42a785c2826b0dfca3381351ad5056e34796f505ae0a440fa82df04a101a60b1805d25c2002439382fb052201a40ad85c30072077a0add2e100ba1c9c17d8291001201a42a7815b03a7058c02e92e10e4e00e452b415ba5c2077a038c525066a01c43cd8ce880e31a0433d8cc880d30bec038806906fe338c09ac37f0542074c388963a80d31c1c292815b066a519c444888721d201a49b48375026a33a4bba8cca80d314940348a6080e32b743b9827315c601c49df958885431c1c14688890e5a1b9cb1c4291adea5b44a37428d90520cea13fcce10d02331213bccdf0cfa331201cc68f081a00e2139d5a52b05071e3928599038e11bc2d941f587961c940a4803d03ea5b6c90b829084a34ce403741ef8e862b74571877104a21dca0b1c16300ba4b842e1822d02c60174970800915a207bc605872706fe29920f7c16300ba4b8456880090e4e18342e1896d14ca1cec0f785590a96154c19a8a4e845b153c52b41ef8e1e4d345eb867d0d0a57e20d9c7130e22196c3e5418989aa135c760812b15e20f24579416380ba4b84568800902c6077c0c48c0b06fe06cc37387111a8e34745888d6b09fa36520d9cc0b0e5a074c9a68889068a025a0c4c00925c201740b181df0312) (ReplayFast.packedGroup 6 0x19dc5d78b3d164a0cdc341836f145205745ce817582da2cf4592836f00122ec41bf85330a9e046c28f8b9126d601720aec0090a860dfc5d841158e261c446bc40eda33657fa051c02501da176405196a90d061e3cae640ed8d7209e4051800902ba0e3c08a878f01da5b745dc8207195a05d42cd807482eb1554383849b0f1e4e4c4328fc72b6248cc9a696dd168e24ec49b8b2f17360b1c1658849151a07843758177109e19c4a3e415d81461ae40ae8683165e2c8c2d782a082bb028c00481150f1e2e9c1f887b0822b1844bb3875c814700945a28b2d0d060dbc385849b022a2e94b2687450fd22f140388bb70bd2028c5cc8549246616b4265946305f62d640ae8b8d075a13f42129695156105769fd81fb1779028e596836f0d061c2c5e2849b022a2e94b26870b113a1f540388bb70bd257a45ac815d171a219443980a30a8e2ef20aed37d04460a6208ac53d05ee2f1205fc241017d0136a2e888f0ebe01348dd40ed8aaa002424d871122f64d34447875f0d9a0b141cf8383195901c624d80ec809b1a641ba95430d9500960128b77009a4d445be404d822a56ac012804d0e3e05740fb8209163a2de45c080710d060b6c327954716e901c658e8b5d16f22e0459a868304390096012807126a22eb2038c025022a05749a895ab02ee45b45d18b9717862d0c495892f176a15242d7844b0582527c4578835106e127424984410ea220a442586a1275e174c09591aa804b04540bb804d0e4e01c45d895ab02ba2fd45928683004a2ea20b8cb3d043a2ea2038c11522da057424d804d2b5605c40388683053d05c62a4853d171d01c635c82e506120d3c1b580710ca612bc0ba8bb880e30dac164849b0d72585c439887110f643a442685d7072a05c4384870b073201c20b8c49b0d7205c49c98dc709665b94346859d1b8615746d98403051a2e6a1a7c49b053f0a7c591430989f20c243298b668613126c184840f15a22ffc339949306ea0432184c49b02e22dba14fcb2f164e07062d781c084af095c82f40258d321c54329873b06121c2417481971f922204432849f0ebe0aec3638993132a0cfc14f80250fb10c266398cd3043b1c2c1b241f78e121c2c62941d786125a0430140bd8e32025c6d685e7017907062e893ad2b5105c639d93df05d248cc9c985af073633720aec635022b013438f8115230648440ca84af03c60ccc9a884a506b21dec0ae865305bd057624d868305d20b7a08ac04d26a21dec0ca834d094a078c24d833306b21cec38f87330c9e04542d7835e822b1a0c3f7923305921c2c59940ed8ca60ba2074c1e30a9a15241b0404dab564d4402680e9295217f438f93b90ade45b41d18375294e03b2074c04d295245c405991ff267e17dc2fe83a70746122c0428375070a038407d97310aea4f8c1a094910baa09acba181f6809b4d448b885332952193c38f8171009a45b42b793b9074e0e8c1ba838505ce03ec910859f2922075409181ad181632b430884af022a219444b86f51092217416781c102b901360b894a90c9e45c405980e90aea0e8c1ba92210b3e529c1be804d0be606b4a3182ef022b302c6568611095e219444b88730fc20d3c10e40e982e218b48b885610b520e9c0429301022a0fe42e283a306ea0e1417380fb03ae0d143a484e709be19e4b4a842502f6063466b8a3301d22e020c6ca2b01d22de20bdca2d01d22dea0b8c17122da1c7c2b793b907460dd4076ccad04d609e42578881112e218c874815d06b603b47e44171a95245c405987ff07460e141c380e1074e4c0407d818d0aea053c0b885d502f507de50c8a2b14665024516417bae8609ac0bd418d87460e1c05991710e3e15840fb8149031905c60b883410bea0ea602c8428862b06446f2415d965e05745e140678e121c2c6388b4118e631e463a806718a505ee0bd8cad26b20c5213cc2790d0619ec594439d879e0f5c16840d781ae2e621bdc4d106f61674b75858e84f7327413d8cea86cf2ebc5b68bc517320d9c5d243938d5a096c84142ed94622ebc5e28ab105da2e921c0c48b130d0dde6b4812b161d0cce50c8b1706662c6a1b9cb5f14460ccc59b436d941a2a741998aa086d30d8459c41fd8e6a066c0fe4367a7560e548b441fd85e607f437143658e760da414142df85be2d9a1b0cb61066628921afcb3b144e0ccc5b1435b8e2a1c5c5cf4359aaba2dba1aac73b09364b1a16fca2b06662cfa0bacba9173e0b7c5c9407589860d7c03a40dbada64634a01832b01b605d21a6d623069a0ccc513853d14410d3650f855716b906565148b3d06662d9205cc195007700ecb67959b2da500ee1958329017200ea1a5cfeb03163cca1a4c38702e60c9a1a2c03b29210d0628792b286074ee4181433d85fe5c12100ca871ac60804585433b8e2e1422198d69d2c5507e62df842f03f10aee43988a905750c9638f86ff0e060e020fbcfbd03ee039218fc71901790bd654c969b064e3ef4a8d82f4862f34343c98d20862716642df86f10b990c3e29b962c86070c0c5ed836518750c0e1b7836317d90c0625f867085f31cec23940719aaa33f46b5849b00e10bde39d969e823f0c94220406780ce047a16fc53505bd02f625f954901790a0e38a869911020a0c7e442e98e761a647e342dd99b2358c16e8d0285c716bc2e7875085771a6415d42df8e2e)))) (q (q (ReplayFast.packedGroup 6 0x2f44028085058a03d4abe8381277218740bb8303071e171c2f185df0a6616b4059807f0246148c0cd83f301ba0c5c25e82bd0386014c17380e32326042c44c82cf0f3a2c2c16981c881674f0cbc7819d051501fe02b80f5016655f49dc861d0e46068406b8231230e0fcc072807f0bfa0a9203fd57d0c3a22043af85e90e46180c03f864f089e1932072cc29162a09246a7407f8c3a0c749ea84bd00fd035e9dc85e90e46016411583a302c60c6c23c40bd80ae20141c093b90606451428e9311035614cc2cc81bd0bbe16b41e380f50342055c05e84bd088d02f6abe861d113234b441c8d5b067635da03fcb45156219c45cc4001803601fc037814f004e049459683a7050e1324000407f8092015c00d8027060602f42d081e9009217a4391807f074e20142ef8107098a1634283407f8e4603b414c404980360124094807f0092006c06b83a705b2038407882bf020601fc00d8049074e035c16c80e101e20afc2cc80e481e31a4412940e58bbe0e9c2df829a81c303dc2b680ff0352040a06bc07f02be006a03fc01b00920ab4013807f06064ee407a8065014502ce26483a680ff006c013830300924ee4156807f0b460e040fc80e1070a0e8a03fd57d07ce16b48bf825b014636140cb400180fe0002024c01b00924ee40c3407f956202545c64049804e006c18180b3024a053c05e81c7074e0b8402482290af201fc79681911bcd02f68bf8a31174a2f1439d80d7156102ce00d85a126aa009c5e2830322fe199c0ad80658e762d145db8bc1171a2dfc38580bc804f006c38f94db0aca52a48b880b3040a56ac9a8864f0a6603c42d283a7074618b416280850a5e4c041ba8385294e039407081030cf217cc2fd80fb28c232b401381d50b5a162438282ef095e05ec0c685e700ca2e8c5be86f7172d019610b86951702019451940f181ce006ca6d8205029e52a49a895ab0aca1c7c1d3848b010a14bc980880507f24d9c2f985fb004e06342ea8a27144228cc511915d145d039e143801a804b325c39d8c93189a322c012957918ba58947e582ba81cb4f1c7d583f7077a163a064cfab2dca5a044b940bd8ca61a6407840af98da32a46a28c0f1a960bc41a840498092290a051c25b2afa18746d88d29192e364c6d48d77196236bc101818f0ca612fc17885e70ead025e6928c291b1e36946578dab07c2095a024ca7f029e04940578049142d01762bb950f029e04949d782011e5900965ed86831925006e00d80250082028c04b8009083e288410381dd17020174b258075043a0dfc58e867f16f5017600d8b8109a6025c387801b004a0104051841f1442081c0ee8b77001206fc1bf816b0a66046c02e858516e5028e00d809716ea2ddc38980090a7e1cb444390e91702482c3a84097803600945bf407b86f20324396888721d201ec0d78c5e80f701ec19b8c5b18aa54fc62c407b94d629cca9f8a6e803700940fd801b0cee013c03d8b25175619fc0ba407b814607ec00d8bad0012015c08a8ba900f61cb44478855173a2ec4a248baa80f7150c5ce404f967a0cdc514403f96d60cd45a1401b83f6155400480250036013c01f95cd2dba081c3a78075195a1aac9a682690e220f1caf08bb8807f013c00d81fb0012009439d870f007e51bcb258ad104ca01d4430816b0cfe5aa201fc1fb00121554a2e88890e76013c00d87250e0e34acb25826b10ca04fc00d81fb0e761c1c004855528ba22243928d2b009e0094b25826b00f6219401f816d0d0e08240a4859d08560eac65c83d70c7a1824080844880f71c94b2581fb00f603b4005407b8e4a34ac13581fb0e0e01ec01f8864809f07ec2aa800901462f0ca2e888f0ebe013c09d8b6a809f07ec004855501462f0ca2e88890e7607cc00d8707040e184413c8864803707ec2aa8009004a006c02b83790e5a223c443885521d220cc02795cd2aaa24143a883e10b5e0dd412681ba809f07ec00485550036015c1bc872d11222224b25804f012e03949dc826b01790396608884d01ca0ebc2d7844b2c2a3182072c74110521c1c14782470d0a112c5c140bd995a4d3204bc6c3003501a6414828f012e19fc034409790521c1c147824b0cfe0bc45ca8ba1061a2aba034c30b00d1013eada801a807f0abc33f8132803707ec00480a3007e025c2aa96870e5a224400d934d0482303201fc0a303f6013c00485552d0e1cb4447875f027600fc5b5404f814607ec00485552d0e1cb4447875f02762dac0f980250cce02f41c080bb0b360394005933f01da466c91293bd039e06f44d1819f01ce06840278323073d02ee05d85ed095102f62aa96870e5a224414f801b051a02f464a429f9b06359c2258da6817b1554383828d1b2235d460680bc851b1554b43872d11220dfc120c2411fa6112c60e42418cfe35b4606844b1b1107ee0fd8025175d015e39195e10cbe31bc2ed80571395088e38b954f1306512203ac59b00e908763438533283a046c0b68c6f0a3e059c31e81a484131a1caf08c6f07ae0e742ff869b047d07ee0128b45014600945e08b2d178a1a1cb25836f0e762ac40fd8b990412457c5c642098d0a13f20fdc025014656d45e040eb8ac6046c07540bb86a6114c05d40ed898a03b20fbcdc71b8907866e58dc9272501d603a940a807f131439185e901da4dac01f415d88620dea051c0a3004a) (ReplayFast.packedGroup 6 0x15e259800100ae08ec042c00d02f23d5c946903680af00d40b281a4804b15ccaaf838f029e009402b80092e1a07ccb6e945d111e22443af884d010a0cdc20f844b1675021625980d90556051c0958f5680d7000c0d540538d1e180c30586f9047608ba026d41704a6032c16a8258806700e4347806a803b011c00e85230bd60134000806f07460194a1483a3003e00cc23b805280cb007c019868f0832061200ec04d008e0004347801d0cce109c03f83db0722019203fc6672a261a3c11d87a70c0a0f2c02886f92c1a1e8a039d513006a08ec15c401d87ee01340bb804700021c9c38f91710a664ee40378065003a08ec1d1807306ea1a3c1e584b3071e1824b87841902921dfc0ab807b067e1f648da807f16ea2de45bb8b7d03822e0203fce1724e2015203dc01716e62dd45bb87fb170101ce9dc868f003a08ec02887a280cb0b441ed806480df109c00040658072017601a81650b265b3c195404d808e15d41139171009a015e0128ba500ba20a442482ec809b45c4012800903e61924b6e807b09360132027c72505a213a401a40498d1e08ec1ec87a68047008c2048415212d011e3df8000808b0e8c1d3838707d100e634785ed046a1822013c6ff2afe0832012c04f175d006eabe939300364f7c1cd8980803706c416e8d72802b0af406140138e4a0cf2005c73b0505000600d80010e4e004c005856702da046c206800d00ca16140b3868d00721824b25804680170054b25800b0002009439395cd15a25aa424386852aaa002439380410a860dfa012c00b0002005402b89052aaa1c9c0208543003612b400980092b9a517413880f7110e16b4b648860802b002c00080130036005404f80090e4e573439d955510c212fc02085432d5200fc34187130ec24d3409188ef081d00560058ad1000200fcaaa87270082150cb548683001201ca005c013003604a400080250016006c00a80132c96009c112933f27720e9c88981ef053606f41894027874e0b6407040258036057c00ac013003600040048381002a169416183a7074614cc0428375070a02cc08194610e9248842d6800b114a461c2fe86011702073406040158036004c9dc826b00020024156825501ce302c1bf8ba70e264d3439f82f9059a031a009c0012862000400d8013058614cc1594013803616649aa80010eba5b74387873b055e002400d81f30d06039c00a806f00250056006933f002a14cc1a381b2802b07a413582af03e61a0c0ff96dc80275c3408e934c8003000400d80130aca0764a374013802a000400d802529b6592cabc8b2d2b9a2e945e0873b0d06004c022809b2afa2e6444c882f2c8e0102009c01b004a536c00080150d1a592c01387230bd201241a994d72ef2581499f82210025012600d802529b6000400a964b0b4a009c024866917825734596868300822e9424882650d1a1c5c172864f0d9a21cc3e183cd19a20dd42d69493036a01fc3d98231230e040413d90fd034501fe1eb839d0bfe094410540498002006c01294db002a592c01385e90e4602943d482d1086e11e41278321065205a40ef80a10719009e020868d165a2f0434195cd174a1c5c39d86692af2199c06480bb2afa2e6401384910a6e4e4c1839624804f199c020866905ca1ab412d839320f2101c83e4025802a000400d946f06b20ccc38f873326a2193c33084a503c60b7c341835f004e124401240278d321c5412286c506ea21d417a8853017d0096a37871f0e6a14cc399864f040a0da49a884a503c6198416f967b0d3256a445588ad106e1d7ca51844d16c500560008ad10036009ca6d8b2d2b9a2ac439d8025002a159c08d8c6f00820b943348bc100ca012404d406598de05b434687b329ae0f5c1ce917d049e18cc2504015804a015c01280010036009ca6d95cd0e762ac45968ad105ca19a45e0801501360104024c0950d0617a424b804901fa36e4124975b28ae08c432786d080933b2c0fb945101620f0a00ac0010036009ca6d8b2d17821a0c33482e5174a00942f495cd0e762b442d1868d008201243d997790202193c03284910d9a21cc7e58b990ada0052032c459016d01261e383d3061e2e62023c93f0349009600d8001004e00940b68725029203ac2b389f1034a011c0898152807305b43468144804b000400d802729b61834ae68d850e762ac45968ad105ca19a45e08683004a124401c809b01fa02546dc886510e6096c3644039965a2f04341866905ca2e94568868d0082199c05d957d173214dc183962503c100965968bc10d062b4401280652b9900965968bc10d062e94ae68d850e762b4434683430cce14cc2b6957d17320c1c012402795a251bc1ac83330e3e1ccc10293510e76193c33084af06d212940f186831f9621cc45482df2b5200e417485ad06e6168cae440018036009c00085a505860e9c1d1862d27720b141ba8385020651842d685bd0092592c2b682e701f6529ca48877d03aa48840f68679026e06b42c4919700fe1c8c9ea83190c8a193c5e28bc109b22ef203fc5ad014636149e3825b015e025c14081f1092e5a5a024c01b00020e9c31683a3070a040c013946107460e141d3862d05861694b25857905ce03fc07d949103aa0d1491084e70b1602aa000c01b000204a400d85990091014e95981a08093006c01380490002015c15680e7074e)) (q (ReplayFast.packedGroup 6 0x5c009801b28de0984333401b8e4a0bf4a8982350d1e19840829619065a0ca4131825f02e60e32009c001000e0bf411a802f002e004c391824f02c65b4c196832904c6097c0b4838c8027000400395130cce1c7c01c82fd0bda01bc283963c800f001c391801d002e000400f816d0026584c33b801b096601d404d8041008614740d2401b82da0f540d2852300d5004e00b801f003a15a4018809b0cee00f4020849b0ac655f4299816d000e17a439180010d1e573439d801b0f4e180c11d8013099a0132009c3eb006a0b4423880132902079a00dc6812afa1a3c00d94d726de08ec1ed804d87de57749bd87710b5a04d200dc3c70c9e17fc006956b003500c600385e90002560400f806b00621334aee8118808f17a400095810741010e672803f90c22e6200fc047000e1c8c0269613002e011402086770bd20074000868f00a2026c2598057003e00fc32794d70c06176c0018042807f00f434095cd0936013c01f83c91891014600b80070e460134b0980470bd20074000868f00a2535c30185db06a6000c039816501310146ae6873b0cee00f4020849b2afa193c132867b0d2e3f1cab587752aa9013eae68109174a451c5cc404d808e001cad5857280971acc38d4045808219dc148853d174900fe01e849b0f1e2e9417b870b168900961e884c0801f24145db4007803a005c000868f008a001c392816d2da2052438182ff05f618f43b8800f0cee0104333957d007a105c30181a5093608ec0248533009e026c25983b30d024dec2d692330dce37346e084bb0ca60ddcb12400f82da15a40d240078002005c00e8045000e557c2b9803d0082199c34781d7001e0094a91803f05521e9a01fd30f230a0664044403d807e2f02012c04110da050c2598451222d003e06580df0972003c987886c800f1c7c39a871f004a0bec01b832d004a1c7c17d8001006e55041c4837502fa005c00e8533000e011402684b304de055c0b2819d03360ad400f823b00a60164327809d00ce1794175846500f201c41f8877700f60194473805506e22cca01bd4172d9e0d5a012c017003a1c7c0038001008a1a3c01b81490c1208ec02e8523034200948ea4037802e1dc400e871f000e0004022804d09661a3c0b2819d006e024c025803d04760a24584805d0852033486c860307f22a643278cad00e20f1403384250eee220440b805126b601965d8817116c901465b8820f16bd00f60008017003a01340038037009605940b4871f0d1e18243808429007a104404e921704b1012e347941704a6032c1588258806f4c6c00e819b033a059400b871f0a66001c0008045009a1a3c01b82310476017421484d1056a4acc177818300962a945538aa3079201b2025ce8b010e0c445ba830d166900de1d48608800f000400b801d008a01348a2871f0d1e001c17d843d25de0414028804b2a820a549f98036800f000400b801d008a013428e80070342128c9874007803a0004022804d228a4c6c032933900a2001c307866c80cb1c7c000868f0e6617fc3d140378a3a0f1c0bb826f006e08ec032806d954a2acc5538aa315520b5c55540659bc21dbc041821504661eb43d791b50eca090c05a806c809b45c402694a880ab019405b81c300aa0a74488890d036d01e6315820f154501c65b5820f16f9019665e8cb5197632dc61f867b0bce0c7a026c01d0e3e0004026958100ba019417d847880cb00c4ac081188047008c720405d85a20172026c0490bd605242fb8165033a066c053803480930f3c1ce83d700b9011634786350cce012498e803508a6059407781a50e9a180a019c1a109e2009600190d9064d007600e80172b5651ba00ec01705be06541b684a503c6007425780e900de0dcc1ac86810ca61cec34c80710aa2064c1b884fe803b005c16f84a503c6065424d946f23060d7c1a681c106b1005e00093530002011c0378025002e01bc00e8047000200ccad5868f008a1e9c026877f0006444c1498419189d0136ad5804d0a461122026c23b0bd211d2022c2070d1e147404b95ab0e4a0f6c26683ef0de601142ff82a4808b56ac3478297089100ce023814f002e17a4ad5806f003a1c94000868f0afa00cc3d3823b08ea13341f794530a5a0f14242817325660e92019c57d283a1c94000868f228a021411d85ff25de00d49b783ef07da0c74296401780de011c000802500de007402380010d1e0134009801722da05b4627866700fe23240a984192ed2068200bc01d00021a3c037804d00261c94b068349037a12cc0238065002e025401a8603099a199c8b886ad008a06042e08110802f053c392868f009a5834259823b00fe182c304803322e2193c0a486ad0f460dd428c8079013e005c4aa834b0142049c1858c52814337a40c88f30802f005c0e1818b0629027e06c8a2b146628bc3bb810c80cb12cca42809f003e0194333941d0afa010c0bf4065a95217fc03283a2813f1c94347804d2c1a0f6c04bc23b00a25c3a04ac6ff0bd6013a035c5e903c90076023800100de0074012d63d007100760378001003a56ac2f48723008e1a3caaf8573004a015c29180950f4e01acb0680970efe475488980cb04da0a4a04bc01d0e46011cad585730bd201bcaaf802500ae148c0d540958e460ecc0d280850bfe528418e83b8810b12cc042405780021a3c02b81130c79) (q (ReplayFast.packedGroup 6 0x24f4007837f0a72246a00ec0d301a21acc014801902a6022c0468969140228144808a0b13b21a5c7e74017802a034c06288c1096e03da00ac01900561f9c462400d8002034c06785c528860024ad580010016043cabe808d18ce43d4010800d127a51744448015002604e41bf977f08c254a41628266802b00a400c802b023100364b489e91202005418089d8801720c400040098006000406980d1019e0314004816d025220c4200859f005200640a980c50032559a004c001003200ac00487e726a208fc006942f00150036000801900561f9c11f800d26a20234633964b021e09f4010893503a624f4396837f111201a474f400da6a20004460800b801a24d2004c001011a319c00190f50042024400594db28420354004893d001e005c00dc67921da004a00bc1d30042095439688892afa2192007c461022e54a2005c001001620c400c808b018a034c01080cf01a251a401683fb0d62043c007401598ee2812007c667221e12e42b98eed209e392486090df10da018a005c0010006034c062808d18ce024404594a90c6a12e4008868f0f8a0e8c2ff837508b6004c3de80c501a612e400c910f0052054c48b80910116116c06980cf0b8a00b41fd8021011a008c04389ed11fa05840868902801300a400c815301a6034435b808b011a25a450589d904ba3f3c4804003800200b4001801b0116006401580cf0012513cb37800b001e1dac1798723045a0a142f493d51216005428d8913002e16941cb401b80020024001800b05e61c8c116828500b5005ea0e900a801f56ac005c2f30002034c06880cf018a00a4a34876b065d000e004800101f21c7c9088009000203e49a880d301a2033c062808b010200b40148019011e00ac04686b128d20b7c17584a5000615940ca84b903c6520c24d800b0d2a24a2005d0bd209641847f4907d1dd240ac03083df0546076c13a91ca8007002400080f9018a034c06780d128d251ac19883250006564c1c6400980020024ad58005001d00260028001001e002c0008019011a319c045802900564d44a5491710aca460c0a880110d1e5c3c2fb81d10011004e79181890cfa27f2004c00100120d041d14011818a034c25c80d10d620064047802b047e0b9c4948927126224f4491891711ca1a7424d9060801f242445e83371269002e00080d3019e0314068946b25d60026062801900ee00a40a582188003002c00480010bd2069a005c00100124b840908237012a084a004c00105e600249ea816f25c100260088001001645dc97082f322e604c406d871f1332003c0048a630672086a004d2e122ee0bcc8b9813101b60024386812313321cb4444882903960ce43d040118016592c000800b22ee4b8417991730262036c38f800f003a00c2005c001003a009c0098123000a005c005870700120de412a8011018e1cb4444882913aa091a008c15918d202b2005c0170002001400e801b005e1834008800a805f0004009801b000a005c0918366802f0004002801d002e004c11e823700360504263820d029a00cc182802f274a14cc7e1873b0cce4c7433c86af038900ce002801d005e3f0c018c66705ca19a45e083930ff25a5a017c1410af64e72013c68d0026000400b823d046e006c00e8027005e00c4096813d04220f3c33380a90002005c11b80130036009c0178031027a0f3c34682f3085600dc1c5815c80630024002812305e61fb4114857923fe0c14a2e8889105209cc03e8a5b13aa2972017c0010036004c013801d000a0044091836702be002a013c68d2591007e65681b904f2007a012c1b900172dfc8bf8b9916da2f045e28bb70e12194c005401f83ea4d3200ec23925c1006e00080130e3e006c17980b903fa4b8200dc71f05e603cc8b9803b046e4b8200bd2e10001004e8b98000801f001400040038df20522000c0030d3e0002001c0010f7a000a003c36306a9000e0008017000e4d44a37800f02da004c63795e10cbe08ec03a84450006145c009800f000e00046378235008e5782009c017000e4d44a37800f02da1c940a480010d1e01d400980390c125b4411d82ff05f65064224910f000643646274013802e001c9a8800f28de01d40b680010d1e004c0178235127e0a5c0d040138e4a5b44024870305f61474224877f261e4c4406590d900be500c627400f802e001c9a8801b0cee0114009803f001e1c8caf0865f0bd257341e385af0e2e047c3499156801f001c9a88013002e0114020801b001e00fc25f86772b9a0b042258835106e22444578829109645ec171898109ad004e0038001002631bcaf085e9046a08ec0124013802e001c9a8800f008219dc000868f2b9a004c01782352ee21d5400e4013802e001c9a88677003657342d7800f00820114a37800100261edc04d95eb108e43a4aa78264803755545d240138002009c00b800726a20104a3786770d1e5734009931d0176114c00d823b006a01740b286f92972138c00f80328037003ca378417003a05943aa4013800e4d4400b95cd001e0114020864f0036099400985ad043d007e57e946e8037005c00393510cee0104022800f2b9a193c000801b04ca09dc00985af174900760068ba50b5e088c132401bab9a0114020946f0f8e169c1e9823b094e04bc13280130b5a087c08c40138d3a088c8758ba4800f001c17e80012a26) (ReplayFast.packedGroup 4 0x2000c003800500121dac9bb40098002001c00280030012536c3b58935123e0bcc0108091011a002c00682550e624f540ab84bd0b32588415b400d8016001c00080c5000a242c00191770012536ca2781b921ea1dac179802101a60344067946906521c34006942f129a24d412a934c801b242c010802504aa007a004c00705e600240008005001a4f5425e890b000645dca2781b92cde43d43b58021018a00a400c802b221e002c08785730892402c08c81230b960552006c0090e46000400380d301a2198c0f5804a8013000406980cf0b8a001c002876b01a20314048808d28d22a642cb4005800a001e0018007001a00048b68008801b001c0018001001a536c004400d800e0004006935100110036003800101a60344016800907e6012c000800706ba000400380d1011e0044347941a801309fc49a400780060024ad5800d0252002cabe8001002a0234633802101a6034406780c50032443c00782a70762004c1d183a706ea0b14003893d28ba21bc447875f1262008434b86cd138a125c4da4007804226144b48a0513e6282c00389bc801f000400c80c5221e04a4005802902a61122006c0010006002400a800d2842005c00d95ab011a319c010801d123e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36185 : (runProg 6 (evenMask 217) (s36185,get4 s36185 0) p36185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h80 h84 h91 h94 h100 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7440 u80 80),(R u1 Z4 1)⟩,⟨Z771,(R Z4716 u117 117),Z771,Z771⟩,⟨Z1821,(R Z5247 u100 100),Z1821,Z1821⟩,⟨(R u114 Z2605 114),(R Z6780 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z194,Z3839,Z7729,Z194⟩,⟨Z1103,Z4859,Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z5385,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2786 62),Z6916,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),Z4989,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,(R Z5669 u100 100),Z2206,Z2206⟩,⟨(R u121 Z2962 121),Z7052,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4408 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1579 u27 27),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u109 Z2323 109),(R Z5801 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3692,(R Z7473 u80 80),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z5306 u127 127),Z1837,Z1837⟩,⟨Z2635,Z6832,Z2635,Z2635⟩⟩,⟨⟨Z288,Z3878,Z7809,Z288⟩,⟨(R u7 Z1139 7),(R (R Z4908 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R (R Z5528 u100 100) u117 117),Z2052,Z2052⟩,⟨Z2843,(R Z6938 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z436,(R (R Z4162 u20 20) u84 84),Z436,Z436⟩,⟨(R u91 Z1385 91),(R (R Z5063 u20 20) u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2230,(R (R Z5703 u100 100) u117 117),Z2230,Z2230⟩,⟨(R u121 Z3058 121),(R Z7070 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4466 u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2386 126),(R Z5863 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7268,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7613,(R u1 Z40 1)⟩,⟨Z917,Z4781,Z917,Z917⟩,⟨(R Z1945 u46 46),Z5341,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2659,Z6875,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z3988,Z7828,(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z4928,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R Z5596 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2890,Z6978,Z2890,Z2890⟩⟩,⟨⟨Z482,Z4200,Z482,Z482⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2249,(R Z5743 u117 117),Z2249,Z2249⟩,⟨(R u62 Z3181 62),Z7123,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z653,(R (R Z4512 u100 100) u127 127),Z653,Z653⟩,⟨(R u65 Z1703 65),(R (R Z5190 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2438 109),Z6151,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3524,Z7289,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,Z7681,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z4835,Z1051,Z1051⟩,⟨Z1975,Z5363,Z1975,Z1975⟩,⟨(R u114 Z2694 114),Z6893,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4052 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1228,Z4950,Z1228,Z1228⟩,⟨Z2171,Z5622,Z2171,Z2171⟩,⟨(R Z2928 u128 128),Z7022,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4300 u117 117),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u62 Z1504 62),(R (R Z5117 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2271,Z5771,Z2271,Z2271⟩,⟨Z3337,Z7172,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),Z4596,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5223 u100 100),Z1773,Z1773⟩,⟨(R (R Z2505 u80 80) u128 128),Z6732,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3589,Z7377,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z7456 u80 80),(R u1 Z12 1)⟩,⟨Z777,(R Z4730 u127 127),Z777,Z777⟩,⟨Z1825,Z5261,Z1825,Z1825⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6788 u80 80),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,Z7778,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z4869,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5401,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2812 126),Z6920,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1299 28),Z5010,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2212,(R (R Z5676 u100 100) u117 117),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7056,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4420 u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u91 Z1590 91),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u109 Z2334 109),(R Z5811 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3425,Z7241,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7481 u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z4761 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5310,Z1894,Z1894⟩,⟨Z2643,Z6858,Z2643,Z2643⟩⟩,⟨⟨Z294,Z3882,Z7813,Z294⟩,⟨(R u7 Z1146 7),(R (R Z4912 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z5540,Z2058,Z2058⟩,⟨Z2857,(R Z6942 u80 80),Z2857,Z2857⟩⟩,⟨⟨Z456,(R (R (R Z4176 u20 20) u84 84) u117 117),Z456,Z456⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2237,(R (R Z5707 u100 100) u127 127),Z2237,Z2237⟩,⟨(R u28 Z3080 28),(R Z7076 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4478 u100 100),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1659,(R (R Z5173 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u126 Z2393 126),(R Z5868 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3473,Z7274,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,Z7624,(R u65 Z64 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z4788,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1951,(R Z5348 u117 117),Z1951,Z1951⟩,⟨Z2663,Z6879,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),(R Z4004 u100 100),Z7832,(R u71 Z320 71)⟩,⟨Z1197,Z4934,Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z5604 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2902 u64 64),Z6985,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z486,Z4220,Z486,Z486⟩,⟨Z1461,(R (R Z5102 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2253,(R Z5747 u117 117),Z2253,Z2253⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7149,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4552 u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1723,Z5195,Z1723,Z1723⟩,⟨Z2459,Z6525,Z2459,Z2459⟩,⟨Z3546,(R Z7298 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3822,Z7700,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4839 u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5369 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2729,Z6897,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z337 7),Z4068,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,Z4974,Z1232,Z1232⟩,⟨Z2180,(R Z5647 u117 117),Z2180,Z2180⟩,⟨(R u57 Z2939 57),Z7030,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4308,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u62 Z1513 62),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2278,Z5781,Z2278,Z2278⟩,⟨Z3355,(R Z7189 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z5231 u117 117),Z1790,Z1790⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6747,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3596,Z7391,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7461 u80 80),(R u1 Z16 1)⟩,⟨Z784,(R Z4739 u100 100),Z784,Z784⟩,⟨Z1829,(R Z5267 u127 127),Z1829,Z1829⟩,⟨Z2619,Z6811,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,Z7793,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z4886,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R (R Z5414 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u126 Z2818 126),Z6926,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4139 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5050 u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2220,(R (R Z5689 u100 100) u117 117),Z2220,Z2220⟩,⟨(R u57 Z3020 57),Z7061,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4436,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1607 28),(R (R Z5150 u20 20) u84 84),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5815 u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3443,Z7247,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R Z7485 u80 80),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4766 u20 20) u84 84),Z864,Z864⟩,⟨(R u109 Z1902 109),Z5329,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2648,Z6864,Z2648,Z2648⟩⟩,⟨⟨Z298,(R Z3927 u100 100),Z7820,Z298⟩,⟨(R u71 Z1161 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z5586 u127 127),Z2076,Z2076⟩,⟨(R Z2874 u117 117),Z6955,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z472,(R (R Z4180 u20 20) u84 84),Z472,Z472⟩,⟨(R u91 Z1393 91),(R (R Z5074 u20 20) u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2241,Z5714,Z2241,Z2241⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7081 u80 80),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4494 u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1675 1),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2408,(R Z5872 u127 127),Z2408,Z2408⟩,⟨Z3498,Z7281,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z7634,(R u65 Z68 65)⟩,⟨(R u91 Z961 91),Z4797,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1961,(R Z5352 u100 100),Z1961,Z1961⟩,⟨Z2671,Z6884,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z325 71),Z4022,Z7839,(R u71 Z325 71)⟩,⟨Z1206,Z4939,Z1206,Z1206⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5608,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2910,Z6991,Z2910,Z2910⟩⟩,⟨⟨Z490,(R Z4252 u127 127),Z490,Z490⟩,⟨Z1472,(R (R Z5108 u20 20) u84 84),Z1472,Z1472⟩,⟨Z2257,(R Z5752 u127 127),Z2257,Z2257⟩,⟨(R Z3234 u64 64),Z7155,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4564,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u114 Z1746 114),Z5199,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6714,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3551,(R Z7302 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3826,Z7707,(R Z164 u20 20)⟩,⟨Z1077,(R (R Z4845 u100 100) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5373,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2741,(R Z6902 u80 80),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z4979 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u122 122),(R Z5653 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2945 57),Z7036,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4376 u100 100),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u62 Z1519 62),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2287,(R (R Z5785 u117 117) u127 127),Z2287,Z2287⟩,⟨Z3373,(R Z7197 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,(R Z5235 u100 100),Z1808,Z1808⟩,⟨(R u121 Z2548 121),Z6756,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7419 u80 80),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7467 u80 80),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),(R (R Z4751 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1833,(R Z5276 u127 127),Z1833,Z1833⟩,⟨Z2629,Z6825,Z2629,Z2629⟩⟩,⟨⟨Z269,Z3874,Z7801,Z269⟩,⟨Z1129,(R Z4903 u127 127),Z1129,Z1129⟩,⟨Z2044,(R Z5517 u117 117),Z2044,Z2044⟩,⟨Z2830,(R Z6933 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4150 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R (R Z5059 u20 20) u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2224,(R (R Z5698 u100 100) u117 117),Z2224,Z2224⟩,⟨(R u57 Z3032 57),Z7066,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z574,Z4450,Z574,Z574⟩,⟨(R u28 Z1618 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5848 u117 117),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3451,Z7264,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7562,(R u1 Z36 1)⟩,⟨(R u114 Z908 114),(R Z4772 u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1925,Z5337,Z1925,Z1925⟩,⟨Z2655,Z6869,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3978 u20 20) u84 84),Z7824,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z4924,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),(R Z5591 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,Z6973,Z2878,Z2878⟩⟩,⟨⟨Z478,(R (R (R Z4186 u20 20) u84 84) u127 127),Z478,Z478⟩,⟨(R u28 Z1413 28),(R (R Z5078 u20 20) u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2245,Z5722,Z2245,Z2245⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7117,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4504 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1695 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2426,Z6057,Z2426,Z2426⟩,⟨Z3505,Z7285,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3799,Z7668,Z87⟩,⟨Z1044,Z4827,Z1044,Z1044⟩,⟨Z1971,(R Z5358 u100 100),Z1971,Z1971⟩,⟨(R (R Z2689 u20 20) u50 50),Z6888,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u71 Z329 71),Z4038,Z7846,(R u71 Z329 71)⟩,⟨Z1217,Z4945,Z1217,Z1217⟩,⟨(R Z2161 u46 46),Z5615,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2920,Z7015,Z2920,Z2920⟩⟩,⟨⟨Z500,(R Z4266 u100 100),Z500,Z500⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5113 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2261,Z5758,Z2261,Z2261⟩,⟨Z3322,Z7166,Z3322,Z3322⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨(R u114 Z1758 114),Z5205,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2485,Z6723,Z2485,Z2485⟩,⟨Z3581,Z7326,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3830,Z7717,(R Z189 u100 100)⟩,⟨Z1088,Z4852,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5379,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,Z6911,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z361 71),Z4104,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z4984,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z5663 u100 100),Z2196,Z2196⟩,⟨(R u121 Z2955 121),Z7046,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,Z4386,Z547,Z547⟩,⟨Z1563,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1563,Z1563⟩,⟨(R Z2292 u100 100),Z5797,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3382,Z7215,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4706 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u100 100),(R Z5243 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u114 Z2596 114),Z6761,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3632,(R Z7435 u80 80),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7443 u80 80),(R u1 Z5 1)⟩,⟨Z773,(R (R Z4720 u117 117) u127 127),Z773,Z773⟩,⟨Z1822,(R (R Z5254 u100 100) u117 117),Z1822,Z1822⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6782 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,Z7732,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,Z4861,Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5387,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2787 62),(R Z6917 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4120 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z4990 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5670 u100 100),Z2207,Z2207⟩,⟨(R u121 Z2963 121),(R Z7053 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,Z4414,Z553,Z553⟩,⟨(R u91 Z1580 91),(R (R Z5138 u20 20) u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u109 Z2325 109),Z5808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3390,Z7237,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R Z7477 u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4757 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R Z5307 u117 117),Z1838,Z1838⟩,⟨Z2637,Z6834,Z2637,Z2637⟩⟩,⟨⟨Z290,Z3879,Z7810,Z290⟩,⟨(R u7 Z1141 7),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R Z5529 u100 100),Z2053,Z2053⟩,⟨Z2848,(R Z6939 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z440,(R (R Z4164 u20 20) u84 84),Z440,Z440⟩,⟨(R u91 Z1386 91),(R (R Z5064 u20 20) u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2232,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7073 u80 80),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4468 u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5162 u20 20) u84 84),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),(R Z5864 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7271,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7615,(R u1 Z42 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z4782,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1948 u46 46),Z5342,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2660,Z6876,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z317 7),Z3994,Z7829,(R u7 Z317 7)⟩,⟨Z1177,Z4930,Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R (R Z5597 u100 100) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2897,Z6981,Z2897,Z2897⟩⟩,⟨⟨Z483,Z4204,Z483,Z483⟩,⟨Z1447,(R (R Z5085 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2250,Z5744,Z2250,Z2250⟩,⟨(R u62 Z3192 62),Z7126,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z654,Z4528,Z654,Z654⟩,⟨(R u65 Z1704 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2440 109),Z6507,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3528,(R Z7293 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,Z7683,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z4836,Z1054,Z1054⟩,⟨Z1976,Z5364,Z1976,Z1976⟩,⟨Z2697,Z6894,Z2697,Z2697⟩⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z4951 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,Z5623,Z2173,Z2173⟩,⟨(R Z2929 u128 128),Z7027,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z519 u27 27),Z4302,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u62 Z1507 62),(R (R Z5118 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2272,Z5772,Z2272,Z2272⟩,⟨Z3351,Z7175,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4604,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z5224,Z1787,Z1787⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6733 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3591,Z7378,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7457 u80 80),(R u1 Z13 1)⟩,⟨Z779,(R Z4732 u127 127),Z779,Z779⟩,⟨Z1826,(R Z5264 u117 117),Z1826,Z1826⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6789 u80 80),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,Z7787,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z4871,Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5410,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2813 126),Z6923,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),Z5019,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2214,(R Z5677 u100 100),Z2214,Z2214⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7057,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4422 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u91 Z1591 91),(R (R Z5145 u20 20) u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u109 Z2336 109),(R Z5812 u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7482 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4763 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1895 u45 45),(R Z5311 u127 127),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2645,Z6859,Z2645,Z2645⟩⟩,⟨⟨Z295,Z3883,Z7814,Z295⟩,⟨(R u7 Z1148 7),(R (R Z4914 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R Z5550 u127 127),Z2064,Z2064⟩,⟨Z2858,(R Z6943 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z459,(R (R Z4177 u20 20) u84 84),Z459,Z459⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R Z5070 u20 20) u84 84),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2238,Z5710,Z2238,Z2238⟩,⟨(R u28 Z3091 28),(R Z7077 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4480 u100 100),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u1 Z1663 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R Z5869 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3475,Z7275,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z7626,(R u65 Z65 65)⟩,⟨(R Z943 u27 27),Z4789,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1953,Z5349,Z1953,Z1953⟩,⟨Z2664,Z6880,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z321 71),Z4010,Z7834,(R u71 Z321 71)⟩,⟨Z1198,Z4935,Z1198,Z1198⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5605,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2903 u64 64),Z6987,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z487,Z4228,Z487,Z487⟩,⟨Z1464,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1464,Z1464⟩,⟨Z2254,(R Z5748 u117 117),Z2254,Z2254⟩,⟨Z3231,Z7151,Z3231,Z3231⟩⟩,⟨⟨(R Z678 u46 46),Z4554,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1735 u50 50),(R Z5196 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2461,Z6527,Z2461,Z2461⟩,⟨Z3547,(R Z7299 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7701,Z141⟩,⟨(R Z1074 u117 117),(R Z4840 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),Z5370,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z4072,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1233 u84 84),(R Z4975 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2183 u122 122),(R Z5648 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2940 57),Z7031,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z526,(R Z4310 u127 127),Z526,Z526⟩,⟨(R u62 Z1515 62),(R (R Z5124 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,(R Z5782 u127 127),Z2280,Z2280⟩,⟨Z3357,(R Z7191 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4618 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z5232,Z1791,Z1791⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6748,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3606,(R Z7410 u80 80),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R Z7463 u80 80),(R u1 Z17 1)⟩,⟨Z811,Z4740,Z811,Z811⟩,⟨Z1830,(R Z5273 u117 117),Z1830,Z1830⟩,⟨Z2620,Z6813,Z2620,Z2620⟩⟩,⟨⟨Z247,Z3866,Z7798,Z247⟩,⟨(R Z1126 u94 94),Z4887,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2035,Z5415,Z2035,Z2035⟩,⟨Z2825,Z6927,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4140 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5052 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2221,(R Z5690 u100 100),Z2221,Z2221⟩,⟨(R u57 Z3021 57),Z7062,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z564,Z4441,Z564,Z564⟩,⟨(R u28 Z1611 28),(R (R Z5152 u20 20) u84 84),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5816 u127 127),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3445,Z7257,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7508,(R u65 Z33 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R (R Z4767 u20 20) u84 84) u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u109 Z1908 109),Z5333,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2649,Z6865,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),Z3973,Z7821,(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u100 100),(R Z5587 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6963,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z473,(R (R Z4182 u20 20) u84 84),Z473,Z473⟩,⟨(R u28 Z1406 28),(R (R Z5075 u20 20) u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7094,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4496 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1689 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,Z5987,Z2411,Z2411⟩,⟨Z3500,Z7282,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,Z7636,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4798 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1962,(R Z5353 u100 100),Z1962,Z1962⟩,⟨Z2672,Z6885,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z326 71),Z4023,Z7843,(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R Z4940 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5610,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2911,Z7009,Z2911,Z2911⟩⟩,⟨⟨Z491,Z4260,Z491,Z491⟩,⟨Z1484,(R (R Z5110 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2258,Z5754,Z2258,Z2258⟩,⟨(R Z3235 u64 64),Z7157,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4576 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u114 Z1755 114),Z5201,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6715,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,(R Z7303 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3827,Z7708,(R Z165 u20 20)⟩,⟨Z1078,(R Z4846 u100 100),Z1078,Z1078⟩,⟨(R u7 Z1993 7),Z5375,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2743,Z6906,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4980,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2188 u122 122),(R (R Z5659 u100 100) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2946 57),(R Z7038 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4380,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u62 Z1520 62),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2289 u100 100),Z5786,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3375,(R Z7198 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4668,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u100 100),Z5237,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u114 Z2587 114),Z6757,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3613,(R Z7423 u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7469 u80 80),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4752 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5281 u117 117),Z1834,Z1834⟩,⟨Z2632,Z6827,Z2632,Z2632⟩⟩,⟨⟨Z270,Z3875,Z7802,Z270⟩,⟨(R u7 Z1132 7),(R (R Z4904 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5518,Z2047,Z2047⟩,⟨Z2834,(R Z6934 u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4152 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R (R Z5060 u20 20) u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2225,(R Z5699 u100 100),Z2225,Z2225⟩,⟨(R u121 Z3046 121),Z7067,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z576,(R Z4456 u117 117),Z576,Z576⟩,⟨(R u28 Z1623 28),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5849 u117 117) u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3454,Z7265,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7605,(R u1 Z37 1)⟩,⟨(R u114 Z909 114),Z4774,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1928,Z5338,Z1928,Z1928⟩,⟨Z2656,Z6870,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3979 u20 20) u84 84),Z7825,(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R Z4925 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),(R Z5593 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2884,Z6974,Z2884,Z2884⟩⟩,⟨⟨Z479,(R (R (R Z4187 u20 20) u84 84) u127 127),Z479,Z479⟩,⟨(R u28 (R (R Z1415 u20 20) u27 27) 28),(R (R Z5079 u20 20) u84 84),(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u28 (R (R Z1415 u20 20) u27 27) 28)⟩,⟨Z2246,(R Z5724 u127 127),Z2246,Z2246⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7119,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4506 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u45 45),Z6085,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3506,Z7286,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,Z7669,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z4828,Z1046,Z1046⟩,⟨Z1972,(R Z5360 u100 100),Z1972,Z1972⟩,⟨(R Z2691 u20 20),Z6889,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z330 71),Z4042,Z7847,(R u71 Z330 71)⟩,⟨Z1222,Z4947,Z1222,Z1222⟩,⟨(R Z2162 u46 46),(R Z5616 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2923,Z7017,Z2923,Z2923⟩⟩,⟨⟨(R Z514 u27 27),Z4274,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5114 u20 20) u84 84) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2262,Z5759,Z2262,Z2262⟩,⟨Z3326,Z7167,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4586 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),Z5206,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2491,Z6725,Z2491,Z2491⟩,⟨Z3583,Z7327,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3831,Z7723,(R (R Z190 u84 84) u100 100)⟩,⟨Z1098,(R Z4855 u117 117),Z1098,Z1098⟩,⟨(R u71 Z2007 71),Z5380,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2774 62),Z6912,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4108 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4986,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,(R Z5665 u100 100),Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z7048,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z4388,Z548,Z548⟩,⟨(R Z1574 u27 27),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2293 u100 100),(R Z5798 u117 117),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3384,Z7221,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u80 80),(R Z4708 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1817,Z5244,Z1817,Z1817⟩,⟨(R u114 Z2598 114),Z6763,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3635,(R Z7436 u80 80),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7453 u80 80),(R u1 Z6 1)⟩,⟨Z774,Z4724,Z774,Z774⟩,⟨Z1823,(R Z5255 u100 100),Z1823,Z1823⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6785 u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z4864 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5389 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),Z6918,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4124 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1288,(R (R Z4998 u100 100) u117 117),Z1288,Z1288⟩,⟨Z2209,(R (R Z5671 u100 100) u127 127),Z2209,Z2209⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7054,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z554 28),Z4416,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u91 Z1584 91),(R (R Z5139 u20 20) u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u109 Z2330 109),Z5809,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3422,Z7239,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R Z7479 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4758 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5308 u117 117),Z1871,Z1871⟩,⟨Z2638,Z6856,Z2638,Z2638⟩⟩,⟨⟨Z291,Z3880,Z7811,Z291⟩,⟨(R u7 Z1143 7),(R (R Z4910 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,(R Z5538 u117 117),Z2054,Z2054⟩,⟨Z2850,(R Z6940 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z452,(R (R Z4170 u20 20) u84 84),Z452,Z452⟩,⟨(R u91 Z1387 91),(R (R Z5066 u20 20) u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2233,(R Z5705 u100 100),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7074 u80 80),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4469 u100 100),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5163 u20 20) u84 84),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2390 126),Z5866,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7272,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,Z7619,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4786,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1949 u46 46),Z5345,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2661,Z6877,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z318 71),Z4000,Z7830,(R u71 Z318 71)⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5599,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2899 u64 64),Z6983,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z484,(R Z4208 u100 100),Z484,Z484⟩,⟨Z1455,(R (R Z5086 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2251,Z5745,Z2251,Z2251⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7127,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z657,(R Z4540 u117 117),Z657,Z657⟩,⟨Z1706,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1706,Z1706⟩,⟨(R Z2452 u127 127),Z6513,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3531,(R Z7294 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,Z7684,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z4837 u127 127),Z1070,Z1070⟩,⟨Z1977,Z5366,Z1977,Z1977⟩,⟨(R u114 Z2703 114),Z6895,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u7 Z335 7),Z4058,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1230 u84 84),Z4966,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2175,(R Z5624 u127 127),Z2175,Z2175⟩,⟨(R Z2930 u128 128),Z7028,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u91 Z522 91),Z4304,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u62 Z1509 62),(R (R Z5120 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2274,(R Z5773 u127 127),Z2274,Z2274⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4608 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5228,Z1788,Z1788⟩,⟨Z2507,Z6743,Z2507,Z2507⟩,⟨Z3593,Z7382,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R Z7459 u80 80),(R u1 Z14 1)⟩,⟨Z780,(R (R Z4733 u20 20) u84 84),Z780,Z780⟩,⟨Z1827,Z5265,Z1827,Z1827⟩,⟨Z2613,(R Z6792 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7790,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z4872 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5411 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6924,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4137 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1313,(R Z5020 u127 127),Z1313,Z1313⟩,⟨Z2217,(R Z5678 u100 100),Z2217,Z2217⟩,⟨Z3018,Z7059,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z560 28),Z4432,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1603 u127 127),(R (R Z5146 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2339 109),(R (R Z5813 u117 117) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3428,Z7244,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7483 u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u45 45),Z5327,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2646,Z6860,Z2646,Z2646⟩⟩,⟨⟨Z296,Z3884,Z7817,Z296⟩,⟨(R u7 Z1149 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,(R (R Z5583 u117 117) u127 127),Z2070,Z2070⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6944 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z469,(R (R Z4178 u20 20) u84 84),Z469,Z469⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5071 u20 20) u84 84),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2239,Z5712,Z2239,Z2239⟩,⟨(R Z3092 u64 64),(R Z7078 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,(R Z4487 u100 100),Z599,Z599⟩,⟨(R u1 Z1666 1),(R (R Z5175 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R (R Z5870 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3488,Z7277,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7627,(R u65 Z66 65)⟩,⟨(R u91 Z954 91),Z4790,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1954,Z5350,Z1954,Z1954⟩,⟨Z2665,Z6881,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z4014,Z7835,(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z4936 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),Z5606,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2904 u64 64),Z6988,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z488,(R Z4240 u117 117),Z488,Z488⟩,⟨Z1469,(R (R Z5104 u20 20) u84 84),Z1469,Z1469⟩,⟨Z2255,(R (R Z5749 u117 117) u127 127),Z2255,Z2255⟩,⟨(R Z3232 u64 64),Z7153,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z683,Z4556,Z683,Z683⟩,⟨Z1743,Z5197,Z1743,Z1743⟩,⟨Z2463,Z6683,Z2463,Z2463⟩,⟨Z3548,(R Z7300 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3824,Z7704,(R Z162 u20 20)⟩,⟨(R Z1075 u117 117),(R Z4842 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1987 7),Z5371,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2738,Z6899,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R Z4076 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1234 u84 84),Z4976,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z5649 u117 117) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2941 57),Z7032,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4312 u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u62 Z1516 62),(R (R Z5125 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2281,(R Z5783 u117 117),Z2281,Z2281⟩,⟨Z3359,(R Z7194 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4656,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,Z5233,Z1803,Z1803⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6749 u80 80),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3609,(R Z7415 u80 80),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7464 u80 80),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4748,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z5274,Z1831,Z1831⟩,⟨Z2621,Z6814,Z2621,Z2621⟩⟩,⟨⟨Z267,Z3868,Z7799,Z267⟩,⟨(R Z1127 u94 94),(R Z4897 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,(R Z5416 u127 127),Z2041,Z2041⟩,⟨Z2826,Z6928,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5054,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2222,(R Z5691 u100 100),Z2222,Z2222⟩,⟨(R u57 Z3029 57),Z7063,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4443,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1612 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5846 u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3446,Z7260,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7518,(R u65 Z34 65)⟩,⟨(R u114 Z897 114),Z4768,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1920 u117 117),Z5335,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2651,Z6866,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3974,Z7822,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z4921,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5588 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2876 u127 127),Z6966,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z476,(R (R Z4184 u20 20) u84 84),Z476,Z476⟩,⟨(R u28 Z1407 28),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2243,(R Z5716 u127 127),Z2243,Z2243⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7107,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4500 u100 100) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1692 65),(R (R Z5184 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u45 45),Z6029,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3501,Z7283,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7639,(R u65 Z70 65)⟩,⟨Z1023,(R Z4814 u100 100),Z1023,Z1023⟩,⟨Z1963,(R Z5354 u100 100),Z1963,Z1963⟩,⟨Z2674,(R Z6886 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z327 71),Z4024,Z7844,(R u71 Z327 71)⟩,⟨Z1210,Z4941,Z1210,Z1210⟩,⟨(R Z2157 u46 46),Z5612,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2914,Z7011,Z2914,Z2914⟩⟩,⟨⟨Z492,Z4262,Z492,Z492⟩,⟨Z1487,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1487,Z1487⟩,⟨Z2259,Z5756,Z2259,Z2259⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4580,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1756,Z5203,Z1756,Z1756⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6716 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,(R Z7306 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3828,Z7713,(R Z166 u20 20)⟩,⟨Z1079,(R Z4847 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5377,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2744,Z6909,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z4981,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5660 u100 100),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7042,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z541,Z4382,Z541,Z541⟩,⟨Z1553,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1553,Z1553⟩,⟨(R Z2290 u100 100),(R Z5787 u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3378,(R Z7200 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),Z4700,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z5240,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u114 Z2589 114),Z6759,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3615,(R Z7428 u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7470 u80 80),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4754 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z5282,Z1835,Z1835⟩,⟨Z2633,Z6828,Z2633,Z2633⟩⟩,⟨⟨Z285,Z3876,Z7804,Z285⟩,⟨(R u7 Z1135 7),(R (R Z4905 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z5519,Z2048,Z2048⟩,⟨Z2836,(R Z6935 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4154 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,(R (R Z5701 u100 100) u127 127),Z2226,Z2226⟩,⟨(R u121 Z3047 121),(R Z7068 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z581,Z4462,Z581,Z581⟩,⟨(R Z1630 u64 64),(R (R Z5158 u20 20) u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5850,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3456,Z7266,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,Z7607,(R u1 Z38 1)⟩,⟨(R u114 Z910 114),Z4777,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1931,(R Z5339 u127 127),Z1931,Z1931⟩,⟨Z2657,Z6872,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3980 u20 20) u84 84),Z7826,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z4926,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R Z5594 u100 100) u117 117),Z2083,Z2083⟩,⟨Z2885,Z6976,Z2885,Z2885⟩⟩,⟨⟨Z480,(R (R (R Z4188 u20 20) u84 84) u127 127),Z480,Z480⟩,⟨(R u28 (R Z1417 u27 27) 28),(R (R Z5081 u20 20) u84 84),(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨Z2247,(R Z5734 u117 117),Z2247,Z2247⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7120,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z646,(R Z4508 u100 100),Z646,Z646⟩,⟨(R u65 Z1700 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2428 109),Z6087,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3519,Z7287,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,Z7671,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z4829,Z1049,Z1049⟩,⟨Z1973,(R Z5361 u100 100),Z1973,Z1973⟩,⟨(R (R Z2692 u20 20) u50 50),Z6890,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨(R u71 Z331 71),Z4044,Z7848,(R u71 Z331 71)⟩,⟨Z1223,(R Z4948 u117 117),Z1223,Z1223⟩,⟨Z2164,Z5620,Z2164,Z2164⟩,⟨(R Z2925 u128 128),Z7018,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z515,Z4278,Z515,Z515⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2267,(R Z5760 u127 127),Z2267,Z2267⟩,⟨Z3328,Z7168,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),Z4594,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5207 u127 127),Z1765,Z1765⟩,⟨(R (R Z2503 u80 80) u128 128),Z6726,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3585,Z7336,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3833,Z7726,(R (R Z191 u84 84) u100 100)⟩,⟨Z1101,Z4856,Z1101,Z1101⟩,⟨(R u71 Z2010 71),(R Z5381 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2780 62),Z6913,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4112,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4987 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2200,(R Z5667 u100 100),Z2200,Z2200⟩,⟨(R u121 Z2957 121),Z7050,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4396,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1576 u27 27),(R (R (R Z5135 u20 20) u84 84) u100 100),(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨(R Z2294 u100 100),Z5799,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3385,Z7222,Z3385,Z3385⟩⟩,⟨⟨Z762,(R Z4712 u117 117),Z762,Z762⟩,⟨Z1819,Z5245,Z1819,Z1819⟩,⟨(R u114 Z2599 114),(R Z6764 u80 80),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3642,(R Z7437 u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7454 u80 80),(R u1 Z7 1)⟩,⟨Z775,(R Z4726 u127 127),Z775,Z775⟩,⟨Z1824,Z5258,Z1824,Z1824⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6786 u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,Z7777,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,Z4866,Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z5398,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6919,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z387,(R (R Z4126 u20 20) u84 84),Z387,Z387⟩,⟨(R u28 Z1291 28),Z5005,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2210,(R Z5673 u100 100),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z555,(R Z4418 u127 127),Z555,Z555⟩,⟨(R u91 Z1585 91),(R (R Z5141 u20 20) u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u109 Z2332 109),(R Z5810 u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3424,Z7240,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7480 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4759 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u45 45),(R (R Z5309 u117 117) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2642,Z6857,Z2642,Z2642⟩⟩,⟨⟨Z292,Z3881,Z7812,Z292⟩,⟨(R u7 Z1145 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,Z5539,Z2055,Z2055⟩,⟨Z2851,(R Z6941 u80 80),Z2851,Z2851⟩⟩,⟨⟨Z453,(R (R Z4172 u20 20) u84 84),Z453,Z453⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5068 u20 20) u84 84),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2236,(R (R Z5706 u100 100) u127 127),Z2236,Z2236⟩,⟨Z3071,(R Z7075 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z596 u92 92),(R Z4476 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5164 u20 20) u84 84) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),(R Z5867 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7273,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7623,(R u65 Z63 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4787 u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1950 u46 46),Z5347,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2662,Z6878,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z319 71),(R Z4002 u100 100),Z7831,(R u71 Z319 71)⟩,⟨Z1186,(R Z4933 u117 117),Z1186,Z1186⟩,⟨(R u121 Z2117 121),Z5603,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2900 u64 64),Z6984,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z485,Z4216,Z485,Z485⟩,⟨Z1458,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1458,Z1458⟩,⟨Z2252,(R Z5746 u127 127),Z2252,Z2252⟩,⟨(R u126 Z3207 126),Z7145,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z663,Z4544,Z663,Z663⟩,⟨Z1712,Z5194,Z1712,Z1712⟩,⟨Z2454,Z6515,Z2454,Z2454⟩,⟨Z3545,(R Z7295 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,Z7698,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4838 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z5368,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6896,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z336 7),Z4060,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1231 u84 84),Z4972,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2177,Z5636,Z2177,Z2177⟩,⟨(R u57 Z2938 57),Z7029,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z523,Z4306,Z523,Z523⟩,⟨(R u62 Z1510 62),(R (R Z5122 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2275,Z5780,Z2275,Z2275⟩,⟨Z3353,Z7187,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,Z5230,Z1789,Z1789⟩,⟨(R u57 Z2518 57),Z6744,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7388,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R Z7460 u80 80),(R u1 Z15 1)⟩,⟨Z783,Z4734,Z783,Z783⟩,⟨Z1828,Z5266,Z1828,Z1828⟩,⟨Z2616,Z6810,Z2616,Z2616⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,Z7792,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z4874,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2024,(R Z5413 u117 117),Z2024,Z2024⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6925,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z5049,Z1322,Z1322⟩,⟨Z2219,(R (R Z5679 u100 100) u127 127),Z2219,Z2219⟩,⟨(R u57 Z3019 57),Z7060,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4434,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1606,(R (R Z5148 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R u109 Z2342 109) u125 125),Z5814,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3430,Z7246,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7484 u80 80),(R u65 Z31 65)⟩,⟨Z859,(R (R Z4765 u20 20) u84 84),Z859,Z859⟩,⟨(R u109 Z1899 109),(R Z5328 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2647,Z6861,Z2647,Z2647⟩⟩,⟨⟨Z297,Z3885,Z7818,Z297⟩,⟨(R u71 Z1158 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z5584,Z2071,Z2071⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6945 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z470,(R (R Z4179 u20 20) u84 84),Z470,Z470⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2240,(R Z5713 u117 117),Z2240,Z2240⟩,⟨Z3105,(R Z7080 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z621 u45 45),(R Z4488 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1672 1),(R (R Z5176 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2407,(R (R Z5871 u117 117) u127 127),Z2407,Z2407⟩,⟨Z3489,Z7278,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7628,(R u65 Z67 65)⟩,⟨(R u91 Z958 91),Z4792,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1957,(R Z5351 u127 127),Z1957,Z1957⟩,⟨Z2666,Z6883,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z324 71),Z4021,Z7838,(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z4938,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5607 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,Z6990,Z2908,Z2908⟩⟩,⟨⟨Z489,Z4244,Z489,Z489⟩,⟨Z1470,(R (R Z5105 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2256,Z5750,Z2256,Z2256⟩,⟨(R Z3233 u64 64),Z7154,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z696,Z4562,Z696,Z696⟩,⟨(R u114 Z1744 114),Z5198,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,⟨Z3550,(R Z7301 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3825,Z7705,Z163⟩,⟨Z1076,(R Z4844 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5372 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2740,Z6900,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z4978 u127 127),Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z5652 u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2943 57),Z7033,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4374 u100 100),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u62 Z1518 62),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2284,(R Z5784 u117 117),Z2284,Z2284⟩,⟨Z3372,(R Z7195 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R Z4660 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z5234 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7418 u80 80),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7465 u80 80),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4749,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z5275,Z1832,Z1832⟩,⟨Z2623,Z6824,Z2623,Z2623⟩⟩,⟨⟨Z268,Z3873,Z7800,Z268⟩,⟨(R Z1128 u94 94),(R Z4898 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,(R Z5417 u127 127),Z2042,Z2042⟩,⟨Z2827,(R Z6932 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5057 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2223,(R (R Z5692 u100 100) u127 127),Z2223,Z2223⟩,⟨(R u57 Z3030 57),Z7064,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4444,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1614,(R (R Z5154 u20 20) u84 84),Z1614,Z1614⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5847 u117 117),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3449,Z7261,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7557,Z35⟩,⟨(R u114 Z899 114),Z4771,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1924,(R Z5336 u117 117),Z1924,Z1924⟩,⟨Z2652,Z6867,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z3975,Z7823,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z4923,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),(R Z5589 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6971,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z477,(R (R (R Z4185 u20 20) u84 84) u127 127),Z477,Z477⟩,⟨(R u28 Z1410 28),(R (R Z5077 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2244,(R Z5721 u117 117),Z2244,Z2244⟩,⟨(R (R Z3121 u92 92) u122 122),Z7111,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4501 u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1694 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2425 u45 45),Z6031,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3503,Z7284,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,Z7662,(R u65 Z71 65)⟩,⟨Z1032,(R Z4826 u100 100),Z1032,Z1032⟩,⟨Z1968,(R Z5356 u100 100),Z1968,Z1968⟩,⟨Z2683,Z6887,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z328 71),Z4030,Z7845,(R u71 Z328 71)⟩,⟨Z1212,Z4942,Z1212,Z1212⟩,⟨(R Z2159 u46 46),(R Z5613 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2917,Z7012,Z2917,Z2917⟩⟩,⟨⟨Z493,Z4264,Z493,Z493⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5112 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2260,(R Z5757 u117 117),Z2260,Z2260⟩,⟨Z3321,Z7163,Z3321,Z3321⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4582,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u114 Z1757 114),(R Z5204 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6718,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,Z7324,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3829,Z7714,(R Z188 u84 84)⟩,⟨Z1082,(R (R Z4848 u100 100) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5378 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2745,Z6910,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z344 7),Z4102,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z4982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z5661 u100 100),Z2194,Z2194⟩,⟨(R u57 Z2948 57),Z7045,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4384,Z546,Z546⟩,⟨Z1557,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1557,Z1557⟩,⟨Z2291,(R Z5788 u127 127),Z2291,Z2291⟩,⟨Z3380,(R Z7201 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),Z4702,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u100 100),Z5242,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u114 Z2590 114),Z6760,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3620,(R Z7433 u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7471 u80 80),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4755 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5294 u117 117),Z1836,Z1836⟩,⟨Z2634,Z6831,Z2634,Z2634⟩⟩,⟨⟨Z287,Z3877,Z7808,Z287⟩,⟨(R u7 Z1137 7),(R (R Z4907 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2049,(R Z5521 u100 100),Z2049,Z2049⟩,⟨Z2839,(R Z6937 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4156 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R (R Z5062 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2228,(R (R Z5702 u100 100) u117 117),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7069 u80 80),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z587,Z4464,Z587,Z587⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5160 u20 20) u84 84),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5852 u127 127),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3458,Z7267,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,Z7608,(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R Z4780 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1937,(R Z5340 u100 100),Z1937,Z1937⟩,⟨Z2658,Z6874,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3986,Z7827,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z4927,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z5595 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z6977,Z2888,Z2888⟩⟩,⟨⟨Z481,Z4192,Z481,Z481⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),(R (R Z5083 u20 20) u84 84),(R u28 (R (R Z1419 u20 20) u27 27) 28),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩,⟨Z2248,Z5736,Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7121,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4510 u100 100) u127 127),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2429 109),Z6095,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3521,Z7288,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,Z7672,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z4831,Z1050,Z1050⟩,⟨Z1974,(R (R Z5362 u100 100) u127 127),Z1974,Z1974⟩,⟨(R u114 Z2693 114),Z6892,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4046 u127 127),Z7851,(R u71 Z332 71)⟩,⟨Z1224,Z4949,Z1224,Z1224⟩,⟨Z2166,(R Z5621 u117 117),Z2166,Z2166⟩,⟨(R Z2926 u128 128),Z7021,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4294,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1499 u125 125),(R (R Z5116 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2269,(R Z5770 u117 117),Z2269,Z2269⟩,⟨Z3335,Z7169,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),Z4595,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,Z5222,Z1771,Z1771⟩,⟨(R (R Z2504 u80 80) u128 128),Z6731,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3586,Z7346,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3837,Z7728,(R (R Z192 u84 84) u100 100)⟩,⟨Z1102,Z4857,Z1102,Z1102⟩,⟨(R u71 Z2012 71),Z5383,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2781 62),Z6915,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4988,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2204,(R (R Z5668 u100 100) u117 117),Z2204,Z2204⟩,⟨(R u121 Z2961 121),Z7051,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,Z4402,Z551,Z551⟩,⟨(R Z1578 u27 27),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u109 Z2322 109),Z5800,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3386,Z7226,Z3386,Z3386⟩⟩,⟨⟨Z770,(R Z4714 u117 117),Z770,Z770⟩,⟨Z1820,(R Z5246 u127 127),Z1820,Z1820⟩,⟨(R u114 Z2602 114),Z6766,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3644,(R Z7439 u80 80),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36185 ok36185)
