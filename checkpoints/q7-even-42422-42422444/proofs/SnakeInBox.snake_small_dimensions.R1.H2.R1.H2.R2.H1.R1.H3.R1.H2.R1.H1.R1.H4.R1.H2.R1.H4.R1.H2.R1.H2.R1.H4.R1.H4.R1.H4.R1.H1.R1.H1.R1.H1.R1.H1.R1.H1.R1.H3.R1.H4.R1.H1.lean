import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31482 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 129204227498147) (lf 9150539933640156676168) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906513037) (lf 828750302298767380) (lf 15906513037) (lf 15906513037)) (lf 8121032777)) (node (node (lf 1319057) (lf 7084324429206577840156) (lf 1319057) (lf 1319057)) (node (lf 864788446912544912) (lf 138004682154094) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406036) (lf 7969786158045244817434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13651140117477859147826)) (node (node (lf 120407194837147) (lf 9371900847131911159852) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019321196232862) (lf 1130507971080994852) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843421) (lf 7969885242734605287460) (lf 1843421) (lf 1843421)) (lf 2007261)) (node (node (lf 10625756967207516225552) (lf 136355146301546) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6912811079) (lf 1130525565817438282) (lf 6912811079) (lf 6912811079)) (node (lf 7181492323) (lf 1071964475802632260) (lf 7181492323) (lf 7181492323)) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 9150593983432754987092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 999900282278887444) (lf 6375989319) (lf 6375989319)) (lf 61030076801099)) (node (node (lf 14161207443) (lf 8633913981795782049820) (lf 14161207443) (lf 14161207443)) (node (lf 170428463464470) (lf 1130517865612050452) (lf 170428463464470) (lf 170428463464470)) (node (lf 8120967257) (lf 7969741125347505913888) (lf 8120967257) (lf 8120967257)) (lf 9224480056518695862450)) (node (node (lf 18143888187405) (lf 139649520484396) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 1130522264866586662) (lf 141300197695649) (lf 141300197695649)) (node (lf 140202833862875) (lf 936849888703545382) (lf 140202833862875) (lf 140202833862875)) (lf 141304358756543)) (node (node (lf 1335331) (lf 9371900854828492554298) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 6124985642184786214924) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930162274341) (lf 1071978769453793374) (lf 59930162274341) (lf 59930162274341)) (lf 3326251))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9371972930014716657754) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513254010252492816) (lf 6493992586751244533782) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 7315742821)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1130531059885998102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454554312) (lf 7305793446681575456800) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 141303956299961)) (node (node (lf 8117414157133615939724) (lf 123158724870216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 1130511270421233712) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 936849888971980842) (lf 53332690018337) (lf 53332690018337)) (lf 1157564758855778496)) (node (node (lf 6778363941) (lf 128655343566906) (lf 6778363941) (lf 6778363941)) (node (lf 14027399365) (lf 7231817308207136849932) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 8191291225207982391364) (lf 57731273252903) (lf 57731273252903)) (lf 3440961))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 9372063005305799114848) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 7969885235038023893014) (lf 14698586323) (lf 14698586323)) (lf 131407411994831)) (node (node (lf 14564139157) (lf 128654404042796) (lf 14564139157) (lf 14564139157)) (node (lf 8523341883) (lf 1130494776672829472) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 828753601907441700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056427)) (node (node (lf 12819112095) (lf 1785946) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 127555697860712) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 7969930285327948841008) (lf 123709890896033) (lf 123709890896033)) (lf 3293453)) (node (node (lf 3288653861) (lf 123158187999296) (lf 3288653861) (lf 3288653861)) (node (lf 15772278987) (lf 936849886958714892) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266394310) (lf 8560262142076933308496) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293515)))) (node (node (node (node (lf 1161964990027153412) (lf 3391835) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129205167022243) (lf 8486529204579442917448) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963874826322060) (lf 7969714097152671875092) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 136904835915977)) (node (node (lf 14027071633) (lf 102265050841116) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 1130493675819008012) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376071239) (lf 1044936278955327514) (lf 6376071239) (lf 6376071239)) (lf 2007251)) (node (node (lf 102815008776339) (lf 119858310889516) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028256) (lf 1130525563267301412) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810589) (lf 8560262117887677497380) (lf 1810589) (lf 1810589)) (lf 1810621)) (node (node (lf 15100813471) (lf 7379562422871689527354) (lf 15100813471) (lf 15100813471)) (node (lf 127007083520195) (lf 1130525566220091472) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772459235) (lf 1044943977549987910) (lf 15772459235) (lf 15772459235)) (lf 3211553))) (node (node (node (lf 1351813) (lf 3506533) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 9371972926716181774420) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 7969876226739257507860) (lf 14027448519) (lf 14027448519)) (lf 109412288176133265261609002)) (node (node (lf 1220629) (lf 8633941003393546321948) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 1130491477466808342) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 7674638256163890004000) (lf 66526426865737) (lf 66526426865737)) (lf 2040053)) (node (node (lf 88521223397517) (lf 123157785346106) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 1130500274902138922) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140202699612367) (lf 1071957877524906022) (lf 140202699612367) (lf 140202699612367)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 7010429357724455305228) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304034852) (lf 7969876249829001691198) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359031))) (node (node (node (lf 1206988891270283277) (lf 3391859) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (node (lf 14027448521) (lf 7969786155846221561878) (lf 14027448521) (lf 14027448521)) (lf 1941739)) (node (node (lf 10805764245) (lf 126454307012636) (lf 10805764245) (lf 10805764245)) (node (lf 12685107373) (lf 1130494776270176282) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 7674737335355692335136) (lf 52232909905947) (lf 52232909905947)) (lf 136904835801273)) (node (node (lf 2214846491) (lf 139651399532616) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1130522265537675312) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 8781650071668893925418) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3219847)) (node (node (lf 94569074278532) (lf 9372062984415078187066) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335817) (lf 7231844329804901122060) (lf 14564335817) (lf 14564335817)) (node (lf 13208337187768711561254) (lf 8781623064364780814404) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3227973))) (node (node (node (lf 113261375897744) (lf 3441021) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8560262110191096102934) (lf 14698569875) (lf 14698569875)) (lf 140203773452495)) (node (node (lf 1777849) (lf 7084387488397454164012) (lf 1777849) (lf 1777849)) (node (lf 106115691405487) (lf 1130512368859136032) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810525) (lf 7010555471708161441828) (lf 1810525) (lf 1810525)) (lf 1007709)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (node (lf 14295834821) (lf 1130517868430622782) (lf 14295834821) (lf 14295834821)) (node (lf 141302345375905) (lf 882809992917844030) (lf 141302345375905) (lf 141302345375905)) (lf 3244303)) (node (node (lf 1333122667527847972) (lf 9371972915721065496640) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1053962173398212802) (lf 7969885229540465754124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 8781695136252470034526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204834) (lf 9371999941716876279880) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695823) (lf 828753600833699860) (lf 1695823) (lf 1695823)) (lf 128108541542600)) (node (node (lf 1812111379) (lf 119857237147676) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 1130507969470382092) (lf 417811) (lf 417811)) (node (lf 6375923735) (lf 7305649331493499338784) (lf 6375923735) (lf 6375923735)) (lf 2023635)) (node (node (lf 981871590655615122) (lf 125355869110316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691389105) (lf 101166210785318) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701915) (lf 7969759143044550311974) (lf 69825498701915) (lf 69825498701915)) (lf 1720444884832075870)) (node (node (lf 106113677893777) (lf 8412580091001303466042) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457260597442) (lf 1130534362850115672) (lf 126457260597442) (lf 126457260597442)) (node (lf 15504007363) (lf 972891881070067792) (lf 15504007363) (lf 15504007363)) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 136353669906516) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 7674755343157132083220) (lf 14966972619) (lf 14966972619)) (lf 131407411765419)) (node (node (lf 10537312403) (lf 8043735265026314502172) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 1130500273559961622) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272277) (lf 891813892027105312) (lf 15101272277) (lf 15101272277)) (lf 16712130791)) (node (node (lf 88521223348365) (lf 139650460008506) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1130514568553513002) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479582) (lf 7969903258232626429990) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099197104318)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 7674512144379207122956) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041039229124) (lf 7969930293024530235454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522871))) (node (node (node (lf 11611021453) (lf 3375481) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (node (lf 14027399313) (lf 972878684648833046) (lf 14027399313) (lf 14027399313)) (lf 1941677)) (node (node (lf 12416458903) (lf 102266124582956) (lf 12416458903) (lf 12416458903)) (node (lf 12684992669) (lf 1130507970409906202) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 8191264183819008819232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9187586568371679461560)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 138001998348358) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212113) (lf 936849889374634032) (lf 123710025212113) (lf 123710025212113)) (lf 3449251)) (node (node (lf 319523) (lf 116561118134336) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 7969732107153134878732) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 8191327255104513048646) (lf 131407277777095) (lf 131407277777095)) (lf 3211591))) (node (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 7231844337501482516506) (lf 48933972254741) (lf 48933972254741)) (lf 1076488969238724782)) (node (node (lf 50031738724379) (lf 8633913990591875072044) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117023) (lf 972865488697360416) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 855785095276511268) (lf 6510321749) (lf 6510321749)) (lf 2056429)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369674949) (lf 1130534361105285182) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005126304) (lf 999903583229689918) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178773)) (node (node (lf 58827831877675) (lf 128655746220096) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027415693) (lf 8781695091172493295628) (lf 14027415693) (lf 14027415693)) (lf 57731273498697) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7674638249566820237332) (lf 7449747535) (lf 7449747535)) (lf 61030211084387)) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (node (lf 4228276263) (lf 1130534357749841932) (lf 4228276263) (lf 4228276263)) (node (lf 6510288981) (lf 8191093047033168429088) (lf 6510288981) (lf 6510288981)) (lf 2056371)) (node (node (lf 1286173) (lf 128654404042796) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 1130512369261789222) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523604059) (lf 855785095410728998) (lf 8523604059) (lf 8523604059)) (lf 141304358953199)) (node (node (lf 15100813457) (lf 9150449853951027707962) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 5534689831825006821388) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 999917876880851032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195179))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 123159932829786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 8781587009179482718228) (lf 16040845519) (lf 16040845519)) (lf 9224444023324234301610)) (node (node (lf 14295474325) (lf 8265123215508996046876) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 1130514567211335702) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 1044936279357980704) (lf 136904298930377) (lf 136904298930377)) (lf 1693419988130267224)) (node (node (lf 103914386137229) (lf 1572928) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 1130534359763107882) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 8781623047872106397734) (lf 1843297) (lf 1843297)) (lf 17249067201)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906183) (lf 8781316788803793485836) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041038983332) (lf 7674737355146901635140) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522875))) (node (node (node (lf 774704907479523460) (lf 3473785) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449600047) (lf 9371981940512506298464) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 7305766419586253045782) (lf 1728595) (lf 1728595)) (lf 69826438324271)) (node (node (lf 12416458901) (lf 119858310889516) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244527) (lf 1130525562596212762) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 8560262115688654241824) (lf 122610245066955) (lf 122610245066955)) (lf 1007723)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 118759604838488) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345490641) (lf 1071957878195994672) (lf 141302345490641) (lf 141302345490641)) (lf 3178765)) (node (node (lf 126455515504802) (lf 8412697187890150195264) (lf 126455515504802) (lf 126455515504802)) (node (lf 1486246156383641666) (lf 8560036924712169029644) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 128108608413863) (lf 8781650087062056714310) (lf 128108608413863) (lf 128108608413863)) (lf 3162443))) (node (node (node (lf 1187981) (lf 3473791) (lf 1187981) (lf 1187981)) (node (lf 4362477585) (lf 138000118751274) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530437) (lf 828753601236353050) (lf 119311307530437) (lf 119311307530437)) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 105564659515436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1144019871287689390) (lf 1130494776941264932) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 14832853205) (lf 972878685588357156) (lf 14832853205) (lf 14832853205)) (lf 2105581)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670170696942895236) (lf 1130531063107223622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 909834889216999492) (lf 6913040483) (lf 6913040483)) (lf 3162395)) (node (node (lf 10994736881380318601250) (lf 9372062987713613070400) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15906463885) (lf 828747003763834900) (lf 15906463885) (lf 15906463885)) (lf 7047274569) (lf 3359063))))) (node (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906414733) (lf 7231844334202947633172) (lf 15906414733) (lf 15906414733)) (lf 13282196222757368004680)) (node (node (lf 1450129) (lf 8043555121041219354652) (lf 1450129) (lf 1450129)) (node (lf 105564995961004) (lf 1130484879725854732) (lf 105564995961004) (lf 105564995961004)) (node (lf 9002984002601856041108) (lf 882806692369694746) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023669)) (node (node (lf 102814874558611) (lf 8265123224305089069100) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 1130514568150859812) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 7969930278730879074340) (lf 15101304989) (lf 15101304989)) (lf 2007229)) (node (node (lf 10805829789) (lf 139653681234026) (lf 10805829789) (lf 10805829789)) (node (lf 6912860231) (lf 1130534361910591562) (lf 6912860231) (lf 6912860231)) (node (lf 6913024067) (lf 936857586492899398) (lf 6913024067) (lf 6913024067)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 9371954912317672259668) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1044936278552674324) (lf 7449731143) (lf 7449731143)) (lf 61030076801067)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 1130525562193559572) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 8560036935707285307424) (lf 8120901705) (lf 8120901705)) (lf 991349)) (node (node (lf 10478164982626875818004) (lf 105565599039546) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7121298999747529801888) (lf 1130525563401519142) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025195679) (lf 972878685722574886) (lf 123710025195679) (lf 123710025195679)) (lf 140204310388959)) (node (node (lf 2617548835) (lf 8265123232001670463546) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 6272559594774731063308) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304280644) (lf 1071984267011932264) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391789))) (node (node (node (lf 9887652997286160605188) (lf 3342703) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709976289488437388) (lf 8634112174264247173210) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513262256791076880) (lf 828753600967917590) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 7315742765)) (node (node (lf 188435) (lf 9150593952646429409308) (lf 188435) (lf 188435)) (node (lf 9224218816401005428890) (lf 1130534358420930582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 7674728328156437577760) (lf 1794139) (lf 1794139)) (lf 136905775456441)) (node (node (lf 8117414155484147122316) (lf 128656283091016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 1130512369932877872) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 972878685991010346) (lf 53332689952801) (lf 53332689952801)) (lf 3162371)) (node (node (lf 6778298373) (lf 9150639005135377612858) (lf 6778298373) (lf 6778298373)) (node (lf 128107668906181) (lf 7305604284502109274124) (lf 128107668906181) (lf 128107668906181)) (node (lf 61029808136231) (lf 8560226106682844512324) (lf 61029808136231) (lf 61029808136231)) (lf 3522881))) (node (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8560181045397803286550) (lf 14295916739) (lf 14295916739)) (lf 131407411994799)) (node (node (lf 1515681) (lf 1409068) (lf 1515681) (lf 1515681)) (node (lf 69823216705583) (lf 1130496975696117792) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 7969741127546529169444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056411)) (node (node (lf 14966595743) (lf 136354072559706) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 138004682702958) (lf 14295802051) (lf 14295802051)) (node (lf 141302345441489) (lf 8191327243009885143088) (lf 141302345441489) (lf 141302345441489)) (lf 3326221)) (node (node (lf 7046750245) (lf 9150593972437638709312) (lf 7046750245) (lf 7046750245)) (node (lf 14698504387) (lf 1044936278015803404) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 8781623070961850581072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 837765199746654370) (lf 125357748158536) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1062970472298791052) (lf 8191075026037589147668) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 136904835899593)) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1130494775330652172) (lf 1466419) (lf 1466419)) (node (lf 6376071191) (lf 7969930273233320935450) (lf 6376071191) (lf 6376071191)) (lf 2007219)) (node (node (lf 120409073901723) (lf 9371927868729675431980) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047604256) (lf 1130534359360454692) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826911) (lf 8781623046772594769956) (lf 1826911) (lf 1826911)) (lf 9445858999802391134396)) (node (node (lf 10805813393) (lf 7822284280641524072506) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 1130534362313244752) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 1071965575314260038) (lf 15369789635) (lf 15369789635)) (lf 3244321))) (node (node (node (lf 1613957) (lf 3539301) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 126458065109076) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 8560172037099036901396) (lf 14966989007) (lf 14966989007)) (lf 109412288167125515646877738)) (node (node (lf 46731190509587) (lf 105563585773596) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576050203) (lf 1130493676490096662) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481672) (lf 7969786161343779700768) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2007269)) (node (node (lf 103914654638235) (lf 126456320278586) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933327044768) (lf 138001058709546) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202699612319) (lf 7969849215037097885734) (lf 140202699612319) (lf 140202699612319)) (lf 9445881521099734106334)) (node (node (lf 11476967587) (lf 9371927876426256826426) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 7231790286609372577804) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474425541) (lf 7674737351848366751806) (lf 128108474425541) (lf 128108474425541)) (lf 3408183))) (node (node (node (lf 1206988891270258692) (lf 3424627) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4228259887) (lf 9150639022727563657306) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 855785094336987158) (lf 15101206735) (lf 15101206735)) (lf 15906726061)) (node (node (lf 1237141) (lf 9371981903129110954012) (lf 1237141) (lf 1237141)) (node (lf 12685107357) (lf 1130496975293464602) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 7969885240535582031904) (lf 52232909840411) (lf 52232909840411)) (lf 9445854497302812360920)) (node (node (lf 2214846487) (lf 119860995244116) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1130525564072607792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 855785096081817648) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227907)) (node (node (lf 125355869642914) (lf 9371846814931498893376) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077641) (lf 7305631306099873546252) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777123) (lf 8781650085962545086532) (lf 131407277777123) (lf 131407277777123)) (lf 3260741))) (node (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 9371999958209550696550) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 8781623039076013375510) (lf 981901281160872082) (lf 981901281160872082)) (lf 140203773452463)) (node (node (lf 972878685320429716) (lf 7822257251347178405932) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405471) (lf 1130514567882424352) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321755) (lf 7231916400593078714404) (lf 6510321755) (lf 6510321755)) (lf 893021)) (node (node (lf 12819095703) (lf 128657893703776) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 1130522266477199422) (lf 15369576645) (lf 15369576645)) (node (lf 9445746397716005191888) (lf 891817192172601406) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260687)) (node (node (lf 162734700625958) (lf 8634112159970596012096) (lf 162734700625958) (lf 162734700625958)) (node (lf 14027415749) (lf 8560181039900245147660) (lf 14027415749) (lf 14027415749)) (lf 9076870067985174806694) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 136352864600136) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465227) (lf 7305658332095684329492) (lf 5436465227) (lf 5436465227)) (lf 136355080093896)) (node (node (lf 1812127763) (lf 123155772080156) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1130514566540247052) (lf 12550824099) (lf 12550824099)) (node (lf 1540282755513466950) (lf 7453223284083444187168) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 2023603)) (node (node (lf 981886983952629915) (lf 9371972904725949218860) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691389089) (lf 134702523793446) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034719) (lf 828759099599880230) (lf 53332690034719) (lf 53332690034719)) (lf 1720444884832075838)) (node (node (lf 123705863938193) (lf 8486367067296275890234) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663258823) (lf 1130531064717836382) (lf 126457663258823) (lf 126457663258823)) (node (lf 15504007331) (lf 999913478834339920) (lf 15504007331) (lf 15504007331)) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 139652204838996) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 7969930269934786052116) (lf 16040714443) (lf 16040714443)) (lf 129207851638955)) (node (node (lf 14295408787) (lf 8265096193911231774748) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124557991190806554) (lf 138001058545686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762026697) (lf 936849888300892192) (lf 136903762026697) (lf 136903762026697)) (lf 17114783975)) (node (node (lf 103914654638229) (lf 119859653066816) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 1130517867088445482) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 7969930279830390702118) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054)) (node (node (lf 12013854883) (lf 9150593969139103825978) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 7969660049559096819724) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 8191291221909447508030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359035))) (node (node (node (lf 10537246853) (lf 3408249) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 9372063002007264231514) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 999900282413105174) (lf 15101206673) (lf 15101206673)) (lf 1957999)) (node (node (lf 1515671) (lf 105564659515436) (lf 1515671) (lf 1515671)) (node (lf 864795044787617948) (lf 1130512368456482842) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584816600607743361050) (lf 7969930276531855818784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445854496202495295672)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 138002266783818) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 972878686393663536) (lf 123710025212065) (lf 123710025212065)) (lf 3514795)) (node (node (lf 843815) (lf 9150539929242110165056) (lf 843815) (lf 843815)) (node (lf 58829979639883) (lf 828753600296828940) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777063) (lf 8560262136579375169606) (lf 131407277777063) (lf 131407277777063)) (lf 3227975))) (node (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 139653681234026) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632900) (lf 7305631313796454940698) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144045712696787118)) (node (node (lf 50031738740763) (lf 102266124582956) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866543) (lf 1130522264463933472) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321693) (lf 882806693040783396) (lf 6510321693) (lf 6510321693)) (lf 2056413)) (node (node (lf 1318945) (lf 128658162139236) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 1130514570432561222) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397715736690848) (lf 1044939579503476798) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195157)) (node (node (lf 58827831894059) (lf 9371999937318829768768) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906463941) (lf 7674521155976508391444) (lf 15906463941) (lf 15906463941)) (lf 7047274597) (lf 3424597)))) (node (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 9371927890719907987540) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7969786154746709934100) (lf 5302214727) (lf 5302214727)) (lf 61030211084363)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (node (lf 4228276247) (lf 1130488178797658132) (lf 4228276247) (lf 4228276247)) (node (lf 5973385289) (lf 828753601639006240) (lf 5973385289) (lf 5973385289)) (lf 1859795)) (node (node (lf 18143888236565) (lf 9150638997438796218412) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171377) (lf 1130514568285077542) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523603999) (lf 882806693175001126) (lf 8523603999) (lf 8523603999)) (lf 141304358953183)) (node (node (lf 15101075617) (lf 9371810782835944980538) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 5682263784414951669772) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1044953873154637912) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 1646725) (lf 3441003) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 9150593986731289870426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 8781650059574266019860) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224435015574619766954)) (node (node (lf 14295408773) (lf 8486484144393913319452) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 1130517865746268182) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 7674701306558673305632) (lf 15101272265) (lf 15101272265)) (lf 206716307144808)) (node (node (lf 6936696433977169445004) (lf 136352327729216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 134702523875376) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 8560289140584953397286) (lf 53332690051161) (lf 53332690051161)) (lf 17249018081)) (node (node (lf 8338730055520019054755) (lf 9371972912422530613306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 7674521151578461880332) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 7969885260326791331908) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1216014783430770704) (lf 3506553) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11879702699) (lf 128657893703776) (lf 11879702699) (lf 11879702699)) (node (lf 696403) (lf 7969849206241004863510) (lf 696403) (lf 696403)) (lf 13503516619794991923246)) (node (node (lf 14563942549) (lf 123156845821996) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956091) (lf 1130531060154433562) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 8560289137286418513952) (lf 122610245066907) (lf 122610245066907)) (lf 1007707)) (node (node (lf 6375858207) (lf 123159932829786) (lf 6375858207) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 138003206307928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025113761) (lf 7969849220534656024624) (lf 123710025113761) (lf 123710025113761)) (lf 3195149)) (node (node (lf 15436406946) (lf 119859653066816) (lf 15436406946) (lf 15436406946)) (node (lf 1486246157188972619) (lf 828755799320117260) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 131407143526599) (lf 8781695123058330501190) (lf 131407143526599) (lf 131407143526599)) (lf 3195211))) (node (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 16845832309) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 7231871359099246788634) (lf 117112149942421) (lf 117112149942421)) (lf 811091)) (node (node (lf 10404369013426501156891) (lf 9371810775139363586092) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1144019871287689374) (lf 1130496975964553252) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810651) (lf 999900283352629284) (lf 1810651) (lf 1810651)) (lf 2105565)) (node (node (lf 10625612834976808796176) (lf 1884262) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 1130534361642156102) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 936856486981271620) (lf 7181475939) (lf 7181475939)) (lf 3195163)) (node (node (lf 102816082665643) (lf 8265096218100487585864) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906513093) (lf 7231817312605183361044) (lf 15906513093) (lf 15906513093)) (lf 66527500738633) (lf 3408215))))) (node (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472298791108) (lf 7305631310497920057364) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 136904835916005)) (node (node (lf 1712273) (lf 8264916049926136627228) (lf 1712273) (lf 1712273)) (node (lf 97318457409680) (lf 1130488178260787212) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002017000365523092) (lf 936849887898239002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056437)) (node (node (lf 120407060603027) (lf 8412697176895033917484) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1130517866685792292) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810645) (lf 8191291207615796346916) (lf 1810645) (lf 1810645)) (lf 1941725)) (node (node (lf 123705863954589) (lf 2031736) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106405347394) (lf 1103500669920936016) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 6913024035) (lf 972886383511928902) (lf 6913024035) (lf 6913024035)) (lf 3522845))) (node (node (node (lf 1155205) (lf 3424613) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 125358553464916) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1071957876316946452) (lf 7449862223) (lf 7449862223)) (lf 61030076604459)) (node (node (lf 14161240211) (lf 9371783744745506291740) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 1130534358286712852) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 828759099197227040) (lf 53332287332425) (lf 53332287332425)) (lf 958565)) (node (node (lf 10478164982626875817996) (lf 116560715481146) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595545776) (lf 1130531060959739942) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862863) (lf 999900283486847014) (lf 140202833862863) (lf 140202833862863)) (lf 140204310388927)) (node (node (lf 2885984291) (lf 8486484160886587736122) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 6493920523659648335884) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076773038304280612) (lf 7305793463174249873470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861))) (node (node (node (lf 1206980094371930116) (lf 3482023) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 7305658333195195957270) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7315693613)) (node (node (lf 253975) (lf 125354795368476) (lf 253975) (lf 253975)) (node (lf 9224227823600260169882) (lf 1130491477735243802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52233044189211) (lf 7969876233336327274528) (lf 52233044189211) (lf 52233044189211)) (lf 141303956185305)) (node (node (lf 8117414157133615890572) (lf 1638472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 1130514568956166192) (lf 15235342531) (lf 15235342531)) (node (lf 53332555800609) (lf 1044936280029069354) (lf 53332555800609) (lf 53332555800609)) (lf 3187075)) (node (node (lf 125905692565667) (lf 9371999934020294885434) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 7969687071156861091852) (lf 14564270277) (lf 14564270277)) (node (lf 13208364209916567371846) (lf 8191327254005001420868) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3547567))) (node (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 128658162139236) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 8781541974282720559126) (lf 14295916691) (lf 14295916691)) (lf 140203773485263)) (node (node (lf 1777825) (lf 136350985551916) (lf 1777825) (lf 1777825)) (node (lf 8523341871) (lf 1130500274231050272) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 828755800930730020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056379)) (node (node (lf 10671579287) (lf 139652607492186) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 1130512370872401982) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 8560262124484747264048) (lf 123709622460577) (lf 123709622460577)) (lf 3162383)) (node (node (lf 7046832167) (lf 9371954901322555981888) (lf 7046832167) (lf 7046832167)) (node (lf 15772246211) (lf 1071957875780075532) (lf 15772246211) (lf 15772246211)) (node (lf 8781695141208057757862) (lf 8560289163674697580624) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 1053937981860438178) (lf 9150611991234194735176) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1062970471896088716) (lf 7674584206371291693076) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1117020816129425608)) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 1130496974353940492) (lf 483379) (lf 483379)) (node (lf 5973270551) (lf 8191327230915257237530) (lf 5973270551) (lf 5973270551)) (lf 2056439)) (node (node (lf 120409073868947) (lf 123156845821996) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 1130496976098770982) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338139) (lf 8560289139485441769508) (lf 6510338139) (lf 6510338139)) (lf 2089087)) (node (node (lf 12953329821) (lf 8043645209526441345082) (lf 12953329821) (lf 12953329821)) (node (lf 113263121064130) (lf 1103503968992739416) (lf 113263121064130) (lf 113263121064130)) (node (lf 15369789603) (lf 972888582535184458) (lf 15369789603) (lf 15369789603)) (lf 3277089))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 128657088397396) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 7674737328758622568468) (lf 16040730831) (lf 16040730831)) (lf 131407411962059)) (node (node (lf 1243008891726479364) (lf 9371810766343270563868) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11585104751532957909034) (lf 1130494776001740822) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622493385) (lf 8560081971703559094304) (lf 123709622493385) (lf 123709622493385)) (lf 2007253)) (node (node (lf 86322065875085) (lf 128655343566906) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602263833815416992) (lf 1130507971483648042) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1144037465621479630) (lf 7969885243834116915238) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 9445881521099734106302)) (node (node (lf 12013838499) (lf 8412724206189379584058) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 7305577262904345001996) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307766132933) (lf 7969885257028256448574) (lf 130307766132933) (lf 130307766132933)) (lf 3424567))) (node (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 9371999951612480929882) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 891813891356016662) (lf 123709085573321) (lf 123709085573321)) (lf 1941733)) (node (node (lf 12416376981) (lf 128653330300956) (lf 12416376981) (lf 12416376981)) (node (lf 12953559213) (lf 1130500273828397082) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 8560181050895361425440) (lf 50033349713947) (lf 50033349713947)) (lf 9445854497302812360888)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1130534360165761072) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 882806693846089776) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260675)) (node (node (lf 125355399856260) (lf 8265096213702441074752) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143177) (lf 7969714092754625363980) (lf 15638143177) (lf 15638143177)) (node (lf 128108608643271) (lf 7969930297422576746566) (lf 128108608643271) (lf 128108608643271)) (lf 3342661))) (node (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 6051252716781923729434) (lf 1744981) (lf 1744981)) (lf 1144045712696983758)) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 1130517866417356832) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241869909) (lf 7969786163542802956324) (lf 6241869909) (lf 6241869909)) (lf 1711434936395595868)) (node (node (lf 14966579351) (lf 1835104) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 1130525565012131902) (lf 13490495621) (lf 13490495621)) (node (lf 8302034753247350751392) (lf 936853188446388286) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293455)) (node (node (lf 162734700625956) (lf 126456722931776) (lf 162734700625956) (lf 162734700625956)) (node (lf 14832771275) (lf 7969930265536739541004) (lf 14832771275) (lf 14832771275)) (lf 1908841) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7674593213570546450452) (lf 5436465223) (lf 5436465223)) (lf 136355080077512)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1130517865075179532) (lf 12550824083) (lf 12550824083)) (node (lf 1540282755513466902) (lf 7674584212968361459744) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 2056419)) (node (node (lf 981886983818403986) (lf 126455380754476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197744825) (lf 138001058676774) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523620447) (lf 7010555472807673069606) (lf 8523620447) (lf 8523620447)) (lf 1720444884831944766)) (node (node (lf 123708011454621) (lf 8633941019886220738618) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250626) (lf 1130534363252768862) (lf 126457663250626) (lf 126457663250626)) (node (lf 15772442819) (lf 1044949475108126800) (lf 15772442819) (lf 15772442819)) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 8412724223781565628506) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 8191291198819703324692) (lf 14966972615) (lf 14966972615)) (lf 9224444023324234498250)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559963) (lf 1130507970141470742) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564368585) (lf 972878685319921696) (lf 14564368585) (lf 14564368585)) (lf 139654621749478)) (node (node (lf 103914654638221) (lf 123158187999296) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570601027) (lf 1130522265135022122) (lf 5570601027) (lf 5570601027)) (node (lf 1144037465621381278) (lf 8191327237512327004198) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 17249067257)) (node (node (lf 15235080355) (lf 9371954898024021098554) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 8191020978444014092300) (lf 119311039013063) (lf 119311039013063)) (node (lf 9003056068993060733092) (lf 8191327250706466537534) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803))) (node (node (node (lf 11610988677) (lf 3424633) (lf 11610988677) (lf 11610988677)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1044936278686892054) (lf 123709085524113) (lf 123709085524113)) (lf 69826438324327)) (node (node (lf 1777815) (lf 109962706092076) (lf 1777815) (lf 1777815)) (node (lf 1564735) (lf 1130514567479771162) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 8560226086891635212320) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056315)) (node (node (lf 6375596059) (lf 1736788) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692805) (lf 138002669437008) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025179345) (lf 999900284157935664) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 127005338427555) (lf 9371900858127027437632) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979607107) (lf 7674593209172499939340) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805324288199) (lf 8781623065464292442182) (lf 135805324288199) (lf 135805324288199)) (lf 3260743))) (node (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 4362477613) (lf 9372063010803357253738) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 7969714100451206758426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144045712428351662)) (node (node (lf 50031738707987) (lf 9371783753541599313964) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551866527) (lf 1130525562998865952) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 891813892295540772) (lf 6241820701) (lf 6241820701)) (lf 2056381)) (node (node (lf 53328528777233) (lf 1867876) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543813) (lf 1130517868967493702) (lf 15369543813) (lf 15369543813)) (node (lf 9445746396616225063072) (lf 1071961177267748926) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227925)) (node (node (lf 10994520702001000833058) (lf 136352327729216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13624713357) (lf 7969669061156398088212) (lf 13624713357) (lf 13624713357)) (lf 66527500755017) (lf 3473749)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8412724220483030745172) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 855785094202769428) (lf 6375989323) (lf 6375989323)) (lf 61030211084331)) (node (node (lf 10403111059) (lf 7084387479601361141788) (lf 10403111059) (lf 10403111059)) (node (lf 4228177943) (lf 1130491477332590612) (lf 4228177943) (lf 4228177943)) (node (lf 8120901717) (lf 7305658338692754096160) (lf 8120901717) (lf 8120901717)) (lf 1859763)) (node (node (lf 18143888236557) (lf 9371999926323713490988) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 1130517866820010022) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424664121374) (lf 891813892429758502) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358953151)) (node (node (lf 123708011454609) (lf 9371846811632964010042) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 5903624713299868942348) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162520133) (lf 1071975470918910040) (lf 59930162520133) (lf 59930162520133)) (lf 3260715))) (node (node (node (lf 1646737) (lf 3457387) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 9371954915616207143002) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 7969714098252183502870) (lf 1712209) (lf 1712209)) (lf 9224444022773874507946)) (node (node (lf 117108525670533) (lf 8634058096983858167836) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 1130522263792844822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711950553) (lf 7969849211738563002400) (lf 16711950553) (lf 16711950553)) (lf 206716307144792)) (node (node (lf 8117288054694580748428) (lf 139650862661696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 138001058758704) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 8781650069469870669862) (lf 53332690051105) (lf 53332690051105)) (lf 17249018049)) (node (node (lf 1351717) (lf 8634112156672061128762) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 7969669056758351577100) (lf 15638012103) (lf 15638012103)) (node (lf 61029942616135) (lf 8560181070686570725444) (lf 61029942616135) (lf 61029942616135)) (lf 3375425))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8191210135125922136086) (lf 6107603027) (lf 6107603027)) (lf 13503584176538181550126)) (node (node (lf 1515669) (lf 125355869110316) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 1130534358689366042) (lf 4362592303) (lf 4362592303)) (node (lf 122610245001371) (lf 8781695102167609573408) (lf 122610245001371) (lf 122610245001371)) (lf 1007675)) (node (node (lf 10805829787) (lf 125358956118106) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910847266820) (lf 138003608961118) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 141302345490593) (lf 7969876242132420296752) (lf 141302345490593) (lf 141302345490593)) (lf 3244301)) (node (node (lf 15436464295) (lf 9371927879724791709760) (lf 15436464295) (lf 15436464295)) (node (lf 13893198019) (lf 828759097855049740) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941383) (lf 7969930299621600002122) (lf 135805726941383) (lf 135805726941383)) (lf 3244363))) (node (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 138002266234954) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 8560036932408750424090) (lf 119311307415701) (lf 119311307415701)) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 9371846803936382615596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9371810785588751483038) (lf 1130500274499485732) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14832853149) (lf 1044936279626416164) (lf 14832853149) (lf 14832853149)) (lf 2105533)) (node (node (lf 10625756950164884652048) (lf 139653412798566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528771) (lf 1130517869235929162) (lf 4899528771) (lf 4899528771)) (node (lf 6778806339) (lf 999906881764573252) (lf 6778806339) (lf 6778806339)) (lf 3244315)) (node (node (lf 129204361732267) (lf 8412670170690432434248) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027366541) (lf 7305604288900155785236) (lf 14027366541) (lf 14027366541)) (lf 8121032805) (lf 3424599))))) (node (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (node (lf 129205167055019) (lf 9150593976835685220424) (lf 129205167055019) (lf 129205167055019)) (node (lf 990906280788394124) (lf 7674566191972782178324) (lf 990906280788394124) (lf 990906280788394124)) (lf 128108608659657)) (node (node (lf 11879587985) (lf 9371720694350722990108) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 1130491476795719692) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002018649834291348) (lf 999900282681540634) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007267)) (node (node (lf 120409073885339) (lf 8634058105779951190060) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 1103500666968145956) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 8191327236412815376420) (lf 14832803997) (lf 14832803997)) (lf 1941693)) (node (node (lf 12953329823) (lf 2080894) (lf 12953329823) (lf 12953329823)) (node (lf 113812943986883) (lf 1130522267685158992) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023779) (lf 999907981276201030) (lf 15504023779) (lf 15504023779)) (lf 3178785))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (node (lf 103915460059301) (lf 9150611997831264501844) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 7674728321559367811092) (lf 14027448523) (lf 14027448523)) (lf 109412288176133265261609034)) (node (node (lf 7748434236364146507923) (lf 8043645193033766928412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1130488178931875862) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 7305703374689027883040) (lf 66526963769429) (lf 66526963769429)) (lf 958549)) (node (node (lf 88521223397525) (lf 119859250413626) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595545760) (lf 1130534359494672422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202833862815) (lf 1044936279760633894) (lf 140202833862815) (lf 140202833862815)) (lf 140204310257855)) (node (node (lf 2886000675) (lf 8634058113476532584506) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 828743704692031500) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076771388835266596) (lf 7674728344649111994430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873))) (node (node (node (lf 1206988890464952324) (lf 3359091) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3288719403) (lf 9371981937213971415130) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791027728) (lf 828759098526138390) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 15906726117)) (node (node (lf 10604437650) (lf 8634112140179386712092) (lf 10604437650) (lf 10604437650)) (node (lf 12953559227) (lf 1130493676758532122) (lf 12953559227) (lf 12953559227)) (node (lf 51133398212635) (lf 8191237162221244547104) (lf 51133398212635) (lf 51133398212635)) (lf 141303956185273)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1130517867491098672) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7969930282029413957674) (lf 53332287299617) (lf 53332287299617)) (lf 3195139)) (node (node (lf 125905692565637) (lf 139650460008506) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 828750301761896460) (lf 15638012101) (lf 15638012101)) (node (lf 13208364209916567371814) (lf 8560262135479863541828) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3178821))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7969930271034297679894) (lf 14698569923) (lf 14698569923)) (lf 140203773485231)) (node (node (lf 14564139169) (lf 139649520484396) (lf 14564139169) (lf 14564139169)) (node (lf 8523341855) (lf 1130507970812559392) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 828759099465662500) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1007725)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 1130514569895690302) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345441441) (lf 8781623053369664536624) (lf 141302345441441) (lf 141302345441441)) (lf 3211535)) (node (node (lf 7046832165) (lf 125357211287616) (lf 7046832165) (lf 7046832165)) (node (lf 15772377291) (lf 7969876222341210996748) (lf 15772377291) (lf 15772377291)) (node (lf 9076843046387410583718) (lf 8560289168072744091736) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 1053944579064430763) (lf 126457259802696) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1062970472298741900) (lf 7969732111551181389844) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 136355080093924)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 1130500272888872972) (lf 417827) (lf 417827)) (node (lf 6376022087) (lf 8781650062872800903194) (lf 6376022087) (lf 6376022087)) (lf 2023651)) (node (node (lf 837756402579759250) (lf 8634103141776224976940) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691421881) (lf 1130500274633703462) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690034767) (lf 828755801064947750) (lf 53332690034767) (lf 53332690034767)) (lf 69826438225983)) (node (node (lf 15100813469) (lf 8265006138411358617658) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278210) (lf 1103509466550960216) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15772475619) (lf 1044946176573243466) (lf 15772475619) (lf 15772475619)) (lf 3326241))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 9371999948313946046548) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7969885233938512265236) (lf 13893198023) (lf 13893198023)) (lf 131407411962027)) (node (node (lf 10182981046450943836164) (lf 7822320292945868685340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 1130496975025029142) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930389) (lf 882806692772347936) (lf 136904298930389) (lf 136904298930389)) (lf 17114800375)) (node (node (lf 103914386186381) (lf 1523770) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 1130512369530224682) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 8191246172719034187814) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 9445881521099733975230)) (node (node (lf 15235063971) (lf 8634085135074296856634) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 7453151215494289850380) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474179749) (lf 8191246185913173721150) (lf 128108474179749) (lf 128108474179749)) (lf 3473719))) (node (node (node (lf 10537279629) (lf 3252619) (lf 10537279629) (lf 10537279629)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (node (lf 15101206729) (lf 936849887629803542) (lf 15101206729) (lf 15101206729)) (lf 15906676909)) (node (node (lf 1319063) (lf 136349911810076) (lf 1319063) (lf 1319063)) (node (lf 12953559197) (lf 138001058578458) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608357357961290) (lf 7969903254934091546656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445854497302812229816)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 138001461477438) (lf 46734143692867) (lf 46734143692867)) (node (lf 12986944727638820388896) (lf 891813893100847152) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3318163)) (node (node (lf 125355869642884) (lf 8412670166292385923136) (lf 125355869642884) (lf 125355869642884)) (node (lf 8560262142083443769540) (lf 828752500785184780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805726957799) (lf 8560226107782356140102) (lf 135805726957799) (lf 135805726957799)) (lf 3162439))) (node (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076869) (lf 828750302701420570) (lf 51133264076869) (lf 51133264076869)) (lf 1144045712696983726)) (node (node (lf 50029859676187) (lf 8264979109117012951084) (lf 50029859676187) (lf 50029859676187)) (node (lf 140200686117039) (lf 1103500666699710496) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869853) (lf 8560081973902582349860) (lf 6241869853) (lf 6241869853)) (lf 2105595)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 1130531062570352702) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 972881985465417790) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326223)) (node (node (lf 1400875) (lf 9371981922920320254016) (lf 1400875) (lf 1400875)) (node (lf 15906513099) (lf 8191327223218675843084) (lf 15906513099) (lf 15906513099)) (lf 66527500755045) (lf 3375445)))) (node (node (node (node (lf 106663500726404) (lf 3342687) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 8265123246295321624660) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7969741118750436147220) (lf 6376005711) (lf 6376005711)) (lf 1925227)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 1130525561656688652) (lf 102266595197074) (lf 102266595197074)) (node (lf 1777753) (lf 7969732118148251156512) (lf 1777753) (lf 1777753)) (lf 2056403)) (node (node (lf 981886983952621714) (lf 9371981911925203976236) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691323553) (lf 1130507971215212582) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338079) (lf 7969786164642314584102) (lf 6510338079) (lf 6510338079)) (lf 14093884496544365527102)) (node (node (lf 12953329809) (lf 105565599039546) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 1130534363923857512) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 1071971072872398928) (lf 15772442787) (lf 15772442787)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3359083) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8634085152666482901082) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 8560226080294565445652) (lf 16040714439) (lf 16040714439)) (lf 9224444023324234498218)) (node (node (lf 10537312389) (lf 9150539909450900865052) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 1130512368188047382) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 999900283084193824) (lf 16711885013) (lf 16711885013)) (lf 2039929)) (node (node (lf 121506840682637) (lf 125357211287616) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1130525563669954602) (lf 5033746499) (lf 5033746499)) (node (lf 1144036915530023070) (lf 8560262118987189125158) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 17249067233)) (node (node (lf 12013887651) (lf 8634103149472806371386) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 8559955859918876213260) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 8560262132181328658494) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491))) (node (node (node (lf 11611119757) (lf 3449251) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 1071957876451164182) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 69826438324303)) (node (node (lf 1319061) (lf 116559775957036) (lf 1319061) (lf 1319061)) (node (lf 4362592315) (lf 1130517866014703642) (lf 4362592315) (lf 4362592315)) (node (lf 122610379350219) (lf 8191327234213792120864) (lf 122610379350219) (lf 122610379350219)) (lf 1040507)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 134704671424600) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345490649) (lf 1044936280431722544) (lf 141302345490649) (lf 141302345490649)) (lf 3383707)) (node (node (lf 11678310562) (lf 8265123235300205346880) (lf 11678310562) (lf 11678310562)) (node (lf 1486237360290619458) (lf 7969741114352389636108) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 135805324288167) (lf 8560289158177139441734) (lf 135805324288167) (lf 135805324288167)) (lf 3293511))) (node (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605713) (lf 139654620758136) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 7969732114849716273178) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9372022478413690945710)) (node (node (lf 10404224882845128286226) (lf 8043645201829859950636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 864796144299262110) (lf 1130534359092019232) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305051) (lf 936849888569327652) (lf 15101305051) (lf 15101305051)) (lf 2105589)) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1130525565549002822) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 891820490707484740) (lf 1859683) (lf 1859683)) (lf 3326229)) (node (node (lf 10994736874783114616866) (lf 139650862661696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14832722061) (lf 6125012668180596998164) (lf 14832722061) (lf 14832722061)) (lf 8121032807) (lf 3490133)))) (node (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 936849887495585812) (lf 7449731147) (lf 7449731147)) (lf 59930565173323)) (node (node (lf 12013723795) (lf 8043618171436002656284) (lf 12013723795) (lf 12013723795)) (node (lf 170428463464486) (lf 1130496974890811412) (lf 170428463464486) (lf 170428463464486)) (node (lf 6510288969) (lf 7674593220167616217120) (lf 6510288969) (lf 6510288969)) (lf 1728691)) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 972868787232243750) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 909828290939273254) (lf 123710025195727) (lf 123710025195727)) (lf 141304358887647)) (node (node (lf 8265006124671624773776) (lf 116560715481146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 6051198665889813790732) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139018789) (lf 1044957171689521246) (lf 57731139018789) (lf 57731139018789)) (lf 3309867))) (node (node (node (lf 13422952580) (lf 3285391) (lf 13422952580) (lf 13422952580)) (node (lf 8707709976289488486540) (lf 125358956118106) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 8560009908611962896406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1941613)) (node (node (lf 954848892909928580) (lf 9371927859933582409756) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 1130525562327777302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 8191210140623480274976) (lf 16711885001) (lf 16711885001)) (lf 141303956300009)) (node (node (lf 8117414157133615939732) (lf 116561655005256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 1130507971886301232) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 828759099868315690) (lf 53332690018385) (lf 53332690018385)) (lf 17248821441)) (node (node (lf 6778298403) (lf 9371981919621785370682) (lf 6778298403) (lf 6778298403)) (node (lf 128107132035269) (lf 828747003226963980) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029942616103) (lf 7969930296323065118788) (lf 61029942616103) (lf 61029942616103)) (lf 3408193))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (node (lf 745555) (lf 7969876227838769135638) (lf 745555) (lf 745555)) (lf 140203773485287)) (node (node (lf 1777813) (lf 126455380754476) (lf 1777813) (lf 1777813)) (node (lf 8523358271) (lf 1130493677161185312) (lf 8523358271) (lf 8523358271)) (node (lf 120410684874907) (lf 6494001601647080685604) (lf 120410684874907) (lf 120410684874907)) (lf 2089211)) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (node (lf 13490495683) (lf 134705745166440) (lf 13490495683) (lf 13490495683)) (node (lf 123709890961617) (lf 7969885249331675054128) (lf 123709890961617) (lf 123709890961617)) (lf 3260685)) (node (node (lf 126455515504802) (lf 8486511185782886891584) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698537163) (lf 7969786150348663422988) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 8191327257303536304202) (lf 131407143297191) (lf 131407143297191)) (lf 3260747))) (node (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 138003608412254) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 828759098794573850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 679987)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019871287591070) (lf 138001058660388) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305045) (lf 1071957877390688292) (lf 15101305045) (lf 15101305045)) (lf 2007277)) (node (node (lf 87046201075363972919820304) (lf 1917034) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5302198343) (lf 1130522267282505802) (lf 5302198343) (lf 5302198343)) (node (lf 6778806307) (lf 1044942878038360132) (lf 6778806307) (lf 6778806307)) (lf 3277083)) (node (node (lf 102815948431523) (lf 116561655005256) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832771213) (lf 7969687075554907602964) (lf 14832771213) (lf 14832771213)) (lf 7047258185) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p31482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c5858ee11d6a2c9c0f18b63172e009401f83bd079a034c5bd8b91091a2b0a761c6e50dbe3b3c17c41cf9dc20bec114822f16722d3412381cf028e05bc0b5816702c22e545618add15ee3adc039805b00e62d8c7618ed8839f073c08c8ed115ba2d8c761c0e301ba2bdc08d8aa48e8b04a476841cf8e8a073a760c60703991d1676b80671dc20bec1178b4d00e63b0c1148b39048e1b9437186df05f20c0c0bd87870e8a1d9402d8eb71d813b8654c82fb1dde3b8457b806d04be3bcc59c8ef71df205bc0b58167172a2b0c56e811d1d6e3b0c76c805b049e075c5934ef985f63bbc12f86e50dbe3be277bc2fb1dde097c37286df1dee3be676782fc9def2a6417d8eef1dc22bdc0088ed315ba04747798b390dea1bc412081a9164e093c00a806d1d861b8c370806502de05ac1f48b9515862e0c75b80931dcf132c7734ef590c21dea779ca9905f63bbc7708af700da3b0c12f82150dca1b8c37086df0446084c5858011002a00747698add023a010c3ac87450ef23bcc17e806502de05ac1f48b9515862e0c04984cb01f13bce17d8ecf1ddf1bd437886e50dc208fc12182651ddd3bc61218eef8356084a776c4310a6d1f3e42f87ce9dd71dec774c8610ecd3b9e07c877b1dcb1d24771c76700b53b860b086e50dbe097c18b82fc85f70bec5b147df8efe20fc3ef4edf8e8a3b763c3817c9db3024c76c4ed582f63af602d8ebd0f0d3b4637286e302250bee37286df1da20c4c17d8b4d06220bf402e828086271b9436f816106260bf217dcecd16720bec10b8b0b04323b5454c4edb8126016c76cc7650ece1d143a487870ef605f428680f89daf1b9436f83009dab00bc37a86f300f2072402c801101ba04fc769c16711f93b4617d8ecd16721bd437986e50dbe017c031825f169a085c10c8b0b153200bc02c82f90626072406e801111fa04fa442c7890ee721843b942fb910a1b9436f830105f609a412f8b27169a07840e58b0a9d9f0c445b14ecd8dca1b847624ecb80ea2e2a764c8751073219c41c4ec78dca1b8c75f4ec584ca083a0e7caf71d8a2d8a0e5c1cb001a073a762c6e50dbe0c4c17c4ec3828e1b94371814902962b7475f8ac29d8314dc5ca4ebf813a045a75ec85f0ec93aee08c811b023a2a9454c8eb9805a016275bc6e30dc2108420e891d96f639645c142fb9d6a0b5475b826904be2c9c5a681e5172e2d8c754803f01d2034c17d891c9d6f1b9436f8301110b05bc0b3816116c62bdc56e8b950dea1bcc37780e901ba2e442b78aa5027e150408d88849d6b1b9436f8eb380ba017c1804eb184d23abe0d481d69d5b06a40ec4eab8dea1bbc37286df007e03a4072805d00be020c19682fc9d531bc434a8685005200ac2db4ea78e263a966fb86b89d470ce41c84ea1801e00540e44e9f8056388a540c079007d247648e860b123d1d5e438875710c7218c376491d8de21a54342836b0b61245e041828491fb1b9437181168f6310d429b42fb95862e4454086e10dbe1b542f68df9123a0bec47e8607122e160435d88510eae20b424685c485f7128c5c842f985f6018c17c47558d5a0da4282847e836b1d543d841b3836606d43504e7b859e142473d4e9d8d5212cc30486ca8ea71d4c42d4e9b809e103a744ce890f651d4642a87510f820c1a74cc7450fca110274bc38109253a4e03385348a9b1bb42a68e9310c93a5672680168f7b1ef43d4c8730f513a4e43388189d2305cc747c0b9027d3a3636b87149097212c34047f390ae1fca745c6df0d5e1cb23dbc80d103e1eda403c873100d3a2643988509d0f06542ba4e8589261fbc3fcc8730ff13a0e37282bf05820a4c1064e818a12013c0c981409cff06e473ec267041939ee0c8804f0281384634a86871c2139e6167870a9cef098c1064e758a0a19341b884049ce7192427d83e7080939c635c8e6f8a9239b642a8857103539ae35585b10e0a11fa734c7350d99399e16f829e9ccb1a9c24d845b08e5398e0d681ab1cad398615f8e570356397e132820c844f06ac113820a9cbb10d47214e5b85da0afa72cc42f06820fa2369c73b0da50b0e37282c90585395e37282c29cab1b7c39c8e53859a1c2a2e6c38f0b9a17543504e5182da031a727c6ed104a215c4344e4d835a06bc3504e4b885e0e32724c43107d1391e21c80689c8b14042054e4382c614ba720c73d0da538fe35886d09c7b104c2214e3b8a02103a71cc3cb007d38de35486d29c6b1aa435786ce9c67156c718c42b08ad38be031819e9c5b1b7c37086e5138938ae30a86110d621b3c37786a09c53020c01f4e27878e00fa712c85f0fc915a613086748ab315a42b0870a8a6315642a8870a8a5b14c4032852c9c3710a470d4e23810a0f0401f4e2182c6156c21585329c3f10a41db838e9c3b10a41db838c9c370edc22b4e198dda0c1c43288670f7d385e32886970d12385628482d10e15384e34b86891c230b3c707c5090e1538362678e0b8dda201c704c87310c5381e133820e9c0b06c41054e038d461aec2d28e0190a6208e43388229bff1a5c34486511bfb14043854dfb89d6134222ac44d08aa01a26fcc6bb0e2637de4288df590e621c26f9c0a5022137c6250849d143d1af635186bc9bdf118c23280169bdb1b7414682d70559077e0d8826303bd37ae27586db0a1a117c26741e983a607a235cc6a30d71) (ReplayFast.packedGroup 6 0x39642658b669f732cb41298b709f6f3e3459b4a9f95c6046c54f4fb580ba018c1424f1f8e2a3c7c56e4fb385ae05ea45fc6e30dbe1c3c26588be9f1f09447c74e258a8638927d8cf9f16da058457a4faf8c4a0f627c8c6df0dc23e421eac2510556001400380fd07aa07e27d6c29b1c113b0e7618b7b08362e0a7d5cb6d02da2ad27d4c76500b53e9e18282ab11d129f67ca824b16591326264825704b22c5a264cb2704aa2dc2189c3131701131637186df165a2cc438784cb148d0f6e212829916ce132c31283da85331b8c36a86df0dc21b9438782ab1356271426584c9098a188c30e8b1b14fa0a647044fa58c4a269a7d1cac30dc61a5434686e10dca07e44de87990bd6218472c87671572107c02d4fa180c619ca7cfc16302de2b9a424c86710921a027cec3b508ad3e6e37186df0dca0b5c16f89aa9f331b8c36f86e513ba0b844c64f9780ca018c54e4b9380c61b8437281a1034e2e4a7cac251048e2cfa7c9c06500c61b7c370841b083e2ddc5ca8f918bbe19da7c7c25916713e362a184449d6f109475b4f8b883a016a7c4cb3f053a2ac27c3c9f313293ba6004805b1dd21d1a7b7c1ab1edd3e1603384569f07150c20b8e249f031f9422247c9909e1f227bfc1ab047d3df618882869ef71b843728225041d3de613086729dcf3b9c02d4f77805e08a47bac1ab03913bae155805b1dd603da712c05b088a38943b24f7396520aac59f4f719ea20c327b7c6e10dca088c1084f6d855607d27b5c4eb08be14342684f6984be0bf27aec0631eb93d0e7a1805a8d771a8c35d4f678dea1bcc37186e504ba0a0402e807d02263d9647e809702893d8e13a830c9ec31bd437986e30dca002c019802f022a045c0ae81449ebf09d44f84f4f8dc21b947a747b590ce1ed23cec83f0f393d7602e8286889b1bcc37186df0dde14b429b844d0ae93d6e04382869eb31fb43dd87629eaf10a47aac33907191d863cf88150ec13d4e12e82869dfb01f41178efc9ea321543e04f4f8362098c1094f4d845e0a127a5c25d03ad3d2635d8f478dda214c43388648f2721143c94f3580ae051238acf3b0e2a0b8479a4f45801600940a281149d7b3af40bf4f43907e1daa7a0c6f50dde035c06e832681931bd437780cd01920c9a3a9c7530fed3cfe12e8eae9cdb39b42a54f3b8dc23cea79ec1e116011c5637087151e771b944964f398dc61b9408b81130dea1bcc008800b012e072411781449e6f21d4404c86710111c5679a86d51e721c5479b88749e731b8c370851912bd3cde43387b51e453cd637086df1305215642b88549e672b447638ab49c5b1ffc40f887a8fe3219c3f84b9384262cb24d7c6e30dc21b9471689a7138626bc4db89bd0a2217bc5c949f3860627cc16f8e2c9e631b84372899513e71b7c37082d705c227ca797c5150e293cb65b3841f16e13cae0b383009e53025c08b4f278bde380a763c1651d8d3c9637186e5012e04b408a4f23851a0b84157490780f6241a790c42d0ce521c643988711d193c7e565862515a93c7636f86e1087219ca78dc42d00d13c6603c8eda953b1b7c3708672953706a40e44a83953a2a6c541811b15092a6e090811d15352a7654e8ac5023e2a1a78bc6df0dc219ba78ac0650ce53c4e20886729e23051c571814902962b2c7638aae9e1f016c77487988f2f217c3cb4f0d804a2a02785c6e30dc22cc472c8b2e9e1301cc0718ae09e0f01dc02d47b390e61eca5bcc5bf0b862de2782c06506012dce58d85c316e51d6e430875a9c131a043768e09108d3c0e3518f018eae3a3277fcb751dee2e2277ec02f00b13bee43087989df306541964ef7886a2a22779c149023a3bbe02d80451dcf1d9442f87589db7009402c4ed98dea1bcc0678ed7819604fa767c6f50de63b36012802702853b0e20f842316e53ae63b4805a9d6b016c1c2876915fb213c3e94a898dc61b7c29b476d8dc61b8420f8423168a39645a143139cb22dda17dc1cf05f60c4c3b64883805238e23d3c077083209ea3a4c42700d10c4e7778ecd04d21bd437986e50dc61b8436f83130602075c032814702de059c00a81a1035205041f487a70e922b945668a8f15fa2ca45a58b45023a132c10d88828e933ad475c8749042e08645444eb9849a2bac5498ad5170201cc08e84251db53ad637a86f302821b8c5468afb15962b8c5988b37043a047426588828f4f05ac7668ecf155d0bee1348eaf05f51db637a86ef0dca1b7c76b8161065a0be23a7c6e10dbe27dc4f8865513d909ee02d876d04f61d3c3d3490782623ae217dc2fb0fbf09a40eb42fb8dea1bc413482fb0476073c37986e30dc2003400880151da63b5c02e8065028e05bc0b0805907d204fc08c87df02d63b0a3efc0111da6068437a86f104d20bec11d82531db23ad44838acd16962d140498425099618941ed87df01f13b8641f877e920f085c3a480dd16a51d2612986e30dc2107c312890703ee1e643a4876700b601cc56284cb15e93ad657e8ac715be2c24581809300e63ad276bc2691dad3b6637a86f104d20bec11d86e50dbe0c04767c0111da6005437186e100ca05bc0b583e915622aac5538ab9157e085c31284cb120d3b0e5578ae316522b2c59b8b3100e609340498eb5884a3b9a17dc6e50dc23ad20e7c6f50de21b9437082fb039e2e441348ec304763ad60d882129723)) (q (ReplayFast.packedGroup 6 0x2a9615589a5154a132c5cb8b948533001414c4f0b804a00fa77fc2a9099a131c310c6210c363822597c005165e2b445648aa7853a2a9a597c00505322cbc21b8ed984c22dee0418068965f40cc5978fc916c92cbe819900b05562dec5978aa59f32066c5524b7b8de61bbc2b88aa5165f3f0c48e829d16352a9680a8b23053a2afa48ec4cb1f860a745914299965a0326586829d155d00160678005165e3c7c5528b7b1dee0dec81186e30dc20a645b38ae71f762dc43128313076e3b6406488bd023a2a42189cb6d15ce1bcc37186ef0dc215c45b48543146d0a6677b837b1e3e247477f829906253bfe1558ef706f61b8c37086e5083e18944d384cb1f7a2bd4430876700b601b403a8a971dfe0edc064491d85563bdc1bd86e30dca2bdc48e8ea9076e3b64064889f023a2a62754cb950de61bbc7544b7b819e1a3434a85eb0dea1bcc37086e516f62d9c58b8b6516e240242e18625137a03c476b88c696f71b8c36f82ab16f62e0c7ec870f20592dee37186df0a6e269615586df0dc21b944d28625138a1c3c7f149a58d1a1a542f580830de61bbc5bd8b950996269459a8ea98ae23aa45c54aa5819e2a9475dc0d316a52a963468b2f0d2a00145bc8ef70bd610ac28590230dc21b945528b1716ca2dc42e18625148626f40788ed9118d2a961558aa51fc23bfa552c2ab0d1a1a542f584110dc21b9455286251f7a26f4430876700b601d457085c315d12a962088061164e2bdc0d3807500b61d9c430877b0f3207d410a8ebb01ee02440658aa496f32de41bd84291e162d9c5c08b8305561c3c7eb4f0b8dde1bcc2b8841120463c2c5b68b9515ea2e24772c0751dca3ef2785c6e30dc2132c7fb8ea915ce2dc42a18625146d3aa637186e50556407c4d1854315ed2de603086950d1a17ac21d843d166a2de45b38b8117060aac3878fd896f32de45b68b9505562e5e3128fe296f31a3434a85eb09963fdc4d28a430c4a2dc24d2c6e30dca0aac80f89a5164e17045cb4b3587961844754803e965f033c81a8f78953f132c80a481396d201d45734005819e0012262cb390d2a1a3459785eb204a1312002cb3120722ce420f8b0d1596408c37186950d1a1b7c5718a9f000a016c0368075151a2ccc06483cb076e178c5bc84c5166e113c29940c9804a38a2002c6e30dbe14dc3b5883f10261d9c430877b15c62ce420f8b0d165a2cdc38784cb0a3a03242a180f91f3600147854a9f95c62cc459c841f20461a543468a9f00b601d4599901b085610a48128b370bd6131254fcb39083e1da442787d3153e2cdc809842b066e40945998385073e035459a4a9f8ece21843bd8a9f165940e60678261010640d40345023a04609441278b16a047408c5965035a06a40e281ecb532077132c5ae503980c240de1308286a06b1bbc37a80d3064d2a7e2658a9ea06710e47bc503184be0c02817c41108363e445b2502d8a6e2e02815c30502f5409e8138ac29f2b2d145948625169929f67ca8a7d165140a63128b32a04f189455750259672170c586502384aa2c3280ed01d00d1408608b80111e95407603e80870289402e2168f7895b3055c0ad8abf1d8e2b62521cb1716e21b8c34a868d0dc217ac5b285c314853e6e37186950d1a1b7c1bd85c30bd6291c387900a9e271b8436f8f129f333e6c7cc5019860a3e62189c6e30dc20c4a3b6c76d16993fe637186df0dc22944524865514892e462648ff917213fde7fb901920364074810901f1f4940865b4842916c9407e37186df0dca0aac38789aaa03b40645c5842916f5406e5998429165d4066216843716e9405e02d90070ecd3e9637186e10dca2ddc59b8b951cb20aac7d28b809c4b142c0f98e24a02b1b8c36f86e5135614544d15013966e10d45975011866e0f5a807c15302aa2db20f9c43d0de61bbc0b985430ae207ca171cae704a22b8a0f9c6e30dbe1b8437289a3147a28dc0f982e3165940362a18a38a0132dc458b86e30d2a1a341bd85eb2011402e5c48b3701164012804c5c31489401e43087daa00b096c0345003961a3dec545500195223dec5964fff9ef6102a54fc0c702a6019c37086e50022023404a821301fa03e41558a9e9ffb01f47fa4ffb8dc61b841f44ff9849a095c5874ff7885610d45ba4ff584ba01a27f0cb7d171618947f04a95952a3dec5994fbd8ef61e643ed8fbc9fc30dec34a868d0dc21b947f08b1c9f2309ac7c84f798dbe1b847bc4ff18dbe1b847f84a9d84ba2a727f9c06100ce0a127dec1531f793fc613586729fdf019c29b4fed885614da7f5c24b04aa2c3a7f4c6e30dbe3f9e21c85369fcb16f44de4fe396462e5434a868d0dc21b945bb8fe18bd63f7e2e189bc9ef7096c7bd4fdd8c4238225b8c1cf16e13a6602d8e990ec93f6e03082869fb32e0c34a868d0dbe1b942f58b73137d3f5e5be86f30dbe1bbc372857115d6150c4da4fd580b61da442787d3070a16ec3374fa784323e9a7e9c6f31fa31bc42054fcf84da19ca7e6c42d0dbe1b847e5c2670ce53f265b6849115693f1e55b8b2f16ca024c7e2c2ab01f93c2e3b388610fb60f5c78540c98dc61b7c5968ae3153e2cdc59c870f0a3a05dc06489dc8edf1dbc02d4fc3957e132c55c491d972a132c48e4fc19586107c55c4fbf909e1d2a7dccf8f1f713ef61ea8fae923b1b8c370891c9f771b8c3708b6516da) (ReplayFast.packedGroup 6 0x7840698afe93af1bcc37186df0dde1b945728b4b00f2132c034842d0ae22d1c2a189d713460b6c51e44c98dc21b7c2648aad80ca3e82545c3b7007d2a1e5708fa71515132600284c9150e2a460718b52950f2cc41558b450dea1b8c36f86ef06522bac1828fe70dc61b944c686df133614645c044c9800a13245438a910dc61b7c71084cb154f038c5ae4aa58dea1bbc547c0e306492a1e264842d0dc61b7c29b890682ff054c37186e116522a34571811d00de0c140bf88a9114e1e341e98f428ed71dac02d4907800a241c265891d01a62d72483c6ef0dea0ca47cc48ed89963e6244fc6f50de61bc4372823f0282241c155889f11da132c57a8fa7152d23b637186e5131a23b41828219150d227e37186e515ca2a3c5a5811d0996227a483c6e316522a345718b37023a0c1426588a68993132448380e31629241e2648b0d0556001458786f50dc61b7c37786e506522b84182898d09963f9c59144c9800a13247f489069547104c78349079fd6054c7e98aa70556069c5528b89082602045a5807700b61d9c430877b0f3207d410a8edb120e0464551809101ed2a9e59b8aa589962a460718a858dea1bbc1928f98899300147f586f50dc61b7c37783291fa63f9c03c8153098a0aac0d38a430ece21843bd879903ea085476d84c9023203ec07b80931f85290e4658b4715da2e240398f8a9197104c02d807700ea2b92264c0790dea1bcc76b8eda898b1bbc37985710dc62ca45718b371666057e18280c98996150c4eb40058dc21b940028063028e03245688ad5159209547cb8f1f15ba3dbc7bd820f083e2b1c5428215003a0a640368ac502be2a9a064c00500c61b8437284c501922c5c2648b2d1ede084c5808ecf03c62dba264c0c914863cb45b884c9000a2c5c5c98b67098a051c02e862511962a947cf8aad076e3c2c548806d00b61d9c4308799007e07dc014821b16012ab600284c514861a34032805d0de61a543788fd3004a2de420285e315570ce41d9838e954b05c44d3c0e3169d232e02e815f02da0c4a064c0c916363e8c75d80c99486131400280630d2a1a3437086e50192084c00a8aab01921bcc7bd8fd0819300145578163154a290c262805d11960edc78580c8914318947c340c98dea1bcc37086e50282032415589a70c4a27cc45089951e822a0a465c8cb1fa52aae76785e31c3d2a96002815f00ba018c37a86ef01a60c9c1434a9f8996407c7544a478e1e150c51e4a439f2e00124dec0e9134b15d429648cb82c6017437986e30dbe1bbc012852d007e231e25d85749177150c4d1474785562a7a262c005028e01947bc8ec3099213145b38b1716e22d945c9833711762ad404988c70c4a2cb48008f6f16020074004874710c21d9c02d849100da3ec2463c68d162e01947bc8b7116ca170c34a85eb0dea1bcc37086e5148626f426580f116da231c5a78163117b037409f48bb962e01947bc8b7116ca170c34686950bd61bd437986e30182057c7d58ae70996290c3128b2d20023dec08e81411175131600284c516363e8c0328f7917062dcc34686950bd61bd437986e30dbe057c0b68b810e1e3f6452382ab01e22cc44658f7b02811316262800500ca3de434686950bd6017403186e10dca26945578163134e2a940f78f6f041e084c10a81a115562c645568ae120062be419b8093023a00740368009117a010a555c29d15562cd40f18ac0954b1a3434a85eb0dc21b9459a8aa516322c3459282ab0c4a3f92557c9a5000a05c448e81871f31269600286f50dde057c0b680d3064e40ec7cc44c58d1a00140328f790d2a17ac2628b1b17062dcc7d18b7d0de61b7c377815f02da2bac2b88b810a861c3c52c44c5800a01947bc84c90d1a1a542f58ec3028e269426281631fa601047bd89a7154a2e5c8014aa5853a3b941558aae934f2c9c14e8ac2898b269400280651ef21bcc3788aa51ffe13124d2c00500ca3de42648ec30dea1bbc0af816d134a13147b780d3064e3e642658b0917122bd47bd89a7152d13162628b36934f01c400e8ef2800b001412d8f7b134e2cbc7e94ecf810600345bcc3bd007d2cbe045842900d1269e002825b1ef61bcc37889a715b2102a4d3c6e5000a1b8412d8213134e020c034843b001a112401f4ad981162aee2158068934f00147bd86f30de2402c20548bd9f7e1d7218ec011018d0a667738046800b1a5434686e10dca001414c8f1f02a6403c5b38b17165a2dc477b86250bd62d9452185c301e626f214cc29915a240cc56c4299a066403a002c6e30dbe00145978f1f05322aec18e8b6716e2020c3128b4f01c6269c29b831386f61b8c3708fbb06260edc01f8027004a3b3c54188bc934f10d45bc431d9fbe0aac37186e10dca0c747d289a7204e18947f1c29d164d3e9637186df0a6e247218ec37b086a2de448e8fa51f32407c18e8b6295770a645978f1f0d1a1a5437086e50bd62aec5b38b1716ca2dc404185c30c4a290c4de84cb01e22db45a788c71d9e00fc07480e308992aee0028abb1fbf2c6c7d1c29d15712aee14c8b2f1e3e00148118aa5151210ac55d4f9b85be227255dc2ab15761a3434a85eb0dc21b947728b270c4a27cc58a831d13293b9637086e5053a2adc56190271fbd2aee1558ec315762c9c5cbcb1d1dca2b8255dc1a7053a2adc5548abb1586409c2e180751f45))) (q (q (ReplayFast.packedGroup 6 0x104c5ba40c9800a3d3c0648b67165a2db404181f316e218941898b651f9203542448b6a83e72db41ed8b650922122455a80d516d503260028f4f01922e0459882ab03e62e0c3878fd7000a3d3c5988aeb0dea1bcc36f86f104f63cfc549814104822c0c08e821b110d07ce5c08aeb0de61b8c37786e5201615c45be8fd70a8614644d140c9800a0324041900f04ba3d3c37a86f11e7e07cc13d82e384820a1213dc08304ba1a543468025007e0f2c1db85e103b907ce17181f315ea01d4209827a85c72e2454f8b3284f71bbc37985711f1e09ec0f98b95166e0aac31281a51e1e07e20f9c6ef0de615c437186df09962a7c59c8a4715c503260028f4f201607cc29984c7019107ce12882e3166e2ccc26581f28a67097478944c78dde1bcc2b88f4f098e2e243a38b32898f3d3c03a8ae30e8e2bd21edc4371f21032680780c900b509ee37186e515f62c2456f82ab099622ea064c76710c21e643b2885f0fca1bd479f8083201609747a786f1050a08541208041004a00fc1cb8f4b03423db454a8fb715c5001600280c902bf038c5674005819200145688acd0dea1bbc1948ac5060a228456840c98192269c064800516ce2b9c0a4827b1e5a057c59f8ae7162e2dc437786f506521b8437283db098e084c0d58f3c898f018c0338a8887b701cc124805b0ece21843cc86e1165a069c3128f5f03ed057e5b38b6d0996057c1ed84c716e21a5434685e31ff1131e04286f50de21b8437283cb110600fc0068025048608421edcb6d16e22b9c0a48b3f00e62c5c1248f2d00b61d9c43087db07b62cb20afcb6d02be2b9a13dcb17098e09ea264c029007d131e21c86df0dc23e84544427b96da132c13d8fcd165a021459f86f50dc61bc437086e5135229240f88909047607944418b6e84f72b9c5b684cb02bf1bbc37986e316d215c480640c981922a440af80050dc61b7c06484c91c42058c28581731fd6054c36a8aa50eda107c44e827b150a131c45089f314f62d5430d807715461bb43b2886510be219c3f288191c7a110429c854b0a660e7c21a8b5091431b7c372899705c227da44ec0e316791e9e37086e5055622823b6c0e316c51d3e37a8a8e8993032454884c9019223b455344c98dde001437a832504f7038c064c15f000a3fac37a86ef0652032413d8b1b168a2bac18280730e9e2e040b68fa284f7032403186ef0dea0014194815f0dc21b94483816d0992083c3d382151f323fac0a9876d060a01cc79883d304f51db67c48b0e89931bbc37a832909921db43d3cae1053a2aa23b6c3051e6218868138fe30c4a0a7458642a98dc61b84372898d132a132c3128b9481931bbc37a80050652057c7f581530dc61b7c0648b1b168a2e0c575830500e60aa43a78b810c422d1457580730dea1bcc37186df0dc22a4c0a08881023a019c45688a90a66195c29c8ebc8e9f2bac5c181530dc61b7c3728eb70e1e016c4ee899b0eca03c442f878702f50aa65a28aeb060a1bbc37a83290dca2cc40bfc2ab132d032637786f5000a0ca40af86e30dbe05fc3b680c9123a0aa457085370dc21b94033820f0452078456f42a99fd61b8c36f8305055214dc59386950d1a10d42f5874e85530c140a986e30dbe0aa4310c5370dc21b94033842b041e085411487a703c22c12154c6e30dbe0aa429b44cd8a720602154c6e10dca019c107822903c22c2a064c6ef0dea0014194815f113a0aa406488ed16450aa637786f5065223b457a40c980f2009437786f506521b8c18288bf13b61bbc37a832911da0c141548a8b0d2a1a340648b790bc50aa626384cd14fe1a5434686d50dc21b942f58b770b86264c4f582a90c4122fe5ca84cb2031229e38789dc913b1bbc37a83290de6050444e86f50de6050457b8af5099622fc54280dd1505227637186d50dc21b9418289c511da29fc54b811d114e227477f88a8938b1b8c5ca8a990996047445340c98dde1bd419486f30ae2032457b8af509963fe2064c3050e9e1b8c5c580c917291db637786f506523fac0a986e30dbe2c3c3b68b4d11da2d2c48e802500f214dc2158435168e2d0c46583370b861da442787d3007e0e5c1c2491d8dc61b7c7f788818dea1bc437086e51de2083a0bfc6ef0dea0014194815f1fd6054c34a868d04de1324483817f00f201a4208842b086a17ac44082ab123a2a8c3b388610f3227140d38fbd164d271637281f90c4a2bdc182899691032ce457183050e9d05fe002815f0dde1bd419484c90de61bc4372823f028205fc54389070dc61b7c7f6800502be1bbc37a832909921bcc0a0817f120e1b8c36f8537034e0aac7f58153082210d444088610ece232c48ecfe116e9220615587991f7a07d410c8a9882ff1bd4378823f1fd61b8c36a86e10dca2ce453c8ae3151a0c1408e817f114e220444e88a909d6133432182a91fb9132636f86e10dca3e547b989c505be26520afc15f0992247454844c98dc2132413386df1e29247637886f5000a1b8426482670dca083c10981ab0486057c03d80690872038c81d8a8482bf132437282670dc2084c0d5800502be2c6c5a281e11605057e00286e10992099c36f8f150de21bd437082670dca083c10981ab0486057c21c807900d1057e37786f506521bcc37189d700f201a42168571123a2c74570815f1645247637786f506522abc48e8f98955f) (ReplayFast.packedGroup 6 0x3fe479d86e101e223320afc7bb0fc503263ac805b90be1de2002c05b16a6001402d8b4e800b001402d80c902ba03b438a817f1e9e1b8c37281170022075c135815e82ff0014763805b02fd032600281f300b63b1c37986f107a6017401f82e31e4a032407543d3800a07cc02d8ec70dea1bcc37186f10dca3b4408b8097028a03ac03c803f01930f241e2840480b7038c00280ed00b60f6c79980dd01d22dac3a3800501da3ccc57380c9167e2d9c0f9814b1e9e29f437a86f307a63b421edc0051d8e0f6c55c80dd01d22dfc22681690c4111365bf8ec7157207cc37a86f31da2051403c803f091611345c043db8192016c7a78a7d000a037407483db098a018c0b487670a662bcc2458af48a67055c3b28073060a14ca3b3c41d1f2514ce37186e50a66045408c8ed48ecb2d242458b4a8a6700440eb44c5800a1bd41ed81f30de63b440a28079007e13142998af30916113457a44c5882201a413584c5076e3b0a299c0051da204640648f4f14fa0f6c0ab853300e61a161828ed48a6700140f986f50de63b440a28079007e03245a4848b089a2d2a1edc0c91e9e29f40028ec70a66106c7e083db156d016e064800501da016c7998b67167e07cc06e80e916d61a14768874782d2122c5b646858de62dac5738b170492052c37a83d38232051403c803f07a62da41db848d16c90f4e0398aa30a8e3b7c3b2405b800a3b1c7ef80050dde1bd406483291f323fac076871507a603a429981570d0a0174035874700b51a1600280c90d1a1bbc37a83291f3203b438a83d301d207cc342803f0ece0f2c36582a48ecf3fac29981570ece1d1c0b4829d1642122c59147479da204643a347679196016c5a3807315d91d1e0ab876510be1e1c14e8b0f15c23c2481545339d8e2aa4558814d00e60c1402d876510be1e1c0c0817b157a150408c8abf02d23b42064c0c9000a1b8c372853302ba4082299c0c904ba3d3c00286f50dde1bc429983271ece3cfc3a2c24100fa0a1a299c0c904ba001434a868d1e9607740068011002a23f402e803f0a66387480583cb0bc114ce00280c91e96004447e81691d8e03b438a805d01d2051c03286e50dc604542998ab916fe18862458b808a67046412e8f4f153a3ee414383030c4213142998ed48c432b8c3128af68a6714cc03a902887ab05a456c40c9800a032437186e502ba045c005874505c71bcc3788fd31c4610320bfc17f1565032600280c916ce1bd437986e30dc21b941718f7b04b6084c0088115028a03745a742e383e6020c01f839715ce03b4799814b0e2a408c596862516e2402c5b488130826016c3b2885f0fca2d3c20980e916d60aa62a3843e82bf2cac3128b628193001404186f50de61b8c37086e501923dec12d8213002204540a28f41050d032600280c902bd07ce01386f50de61b8c3728f4482bf03b438a8ec70c423f7a064d00b0de61bc47ff80050192057a0bfc29d1629057e041826102be0a1413086df0dc219cc03280571da1057e04182610dea1bc417140c9800a3ce40328f78800b00147a780c91e3e057c1358eaf159a09ac5638f1703ce174c56d415f81922b540028f4f1e3e0f6c5698337083609ac5688acb04a2402c1548ad715b60e840bf815f158905fe36f86e1029a01d47ea40c982fe2d3c07180c882ff05fc064800503e6038c3a383d516c51d1e1358f991e3a40f20f9c0c903e62a92266c1a9062709ac0eb41f3819207cc0bf80e316c60c4c1eac7a716a50c4e06480e316a600140648f4f02fe1bd479f86f10626090401280cf010e3d2c0d0825d03ba00fc0c38ff508220e2c1ea4313810e097414241f381922a4400283db20160324043825d03e605fc18980cf1e96068414383d58192038c1288153000a3d3c37186df033606342968edb042a3db43cf88150f021f8481d90111f8d0c4e043825d1e9e1bd43788f3f05c50aa612e86df0dc2174c337417f800a03247a780e3165503260bf8b67000a3d3c59680c905522dc431286f50de61b8c37086e5138229240788b4f117a2332154d02f15ce052459f80731e9e29f41ed8b6500b61d9c43087db066e3fc421c8b6d04f7132c1eb417f8dde1bd40648329000a3d3c372827b168a2bac598830502fd09ee1ea808506262a2c00280c90dde1bd4194827b07aa133418980851e9e1a1437186950d1a1b7c3788e23007e0f2c1e485e10b620aa4227852c85531a3437786850d960aac37982a90ade26bc7ca8625060a2bda266c6ef0dea0ca47a78a7d16723d3c5948ae3060a1d1c59b8073083e054c37186df00b61d9442f8787099a14b23a3c6e30dbe132c45344c58826107c5c543d5800a032437786f506523d3c13d831307aa131437186df098f01740308536898b3d3c37786f506520f5437986e30dbe00fc4d286e30dbe12ec29643d5898a2a7c1558b4b15ea0c14154427b800a1b7c370826b1e4209ea189c6f30de20094015840c84f7001413580c90dde1bd419481531e9e29f436f86e11fe201840328439113e13144eb802514861d9c3b48861109e1dec3cc87d307aa19bc7a783db02a616ec13d8397007d09ee0f9838516ee2dd457484cb00ee3892064c31301920014263808304ba3d3c37a86f1050a3cfc13d82408a673b2c57b44c78106097437a86f30dc61b7c3778287137a0c9a189c0c9000a097478e41f38836)) (q (ReplayFast.packedGroup 6 0x2e0e21185bd07092e06033806103b2003401f4b7f82ca0274063428982ce0ae413282f685070a2402f828296fb0b845bbc6bd16eb37dc7464b738a123cd25b7c9850bfa25d25b6c4bd0da52dae0b9854a96d315e42d24b6788b6126423a47e58fca20825aec45b16b92d962a58b63902e21ea5aec4990ef611d43f9887696ab12f4281856e96a71cf43854b51812e043a5a7c369090d2d3623f8b498d3616c25a2c4610ea92cfe13282fe967b118423f422784ce089a59cc4390ce92cde15186ce966b1fdc3cf4b3389d6152a598c4f908c21202597c7f11046168c33d847289ab146426a4b2d88c21212158c2db05612cae0838142964b13ec2c483e709c22c9431a4b2986e21212593c36f090d2c96329850b0e212c8e3f9847296431e6440a862a963b0dc42db4b1b84060b0a58cc50b09c52c5e2c48634961b0b5415f4b0b89f60f9c2704b0589fa2c12584c8190a912c1608384e296070dbc7354b018b1a005a57fc7f715f7216c35e4af98fe611d257bc0bd09092bd62c6858b002d2bce253847508e602a41a68145081e05cc21e854e95db1a442704aeb8d1e16da574c2c90e152b1e2768ac695cf3d441844ae3832606140344ae18172120256fc49d15a12b76101863695b7038409f4ad79e8e1ae256ac20305792b4e0d5820c95a33d1c35e4acf8e4e0afa092c17702492b2e3bf880b10aa1af2564c57b0c552b1e22e84d2958b099415c8f2a9587107c3ec4ac180f601a255fc00b03912af673d806895731c1c3848404956f13ec27343af86720ebc1c648ed82f623b40214ab587d20cec71d4ab380660732557c12100852aa62c78634954f01bc00f8298954b140c0a24aa384c210b43384a9f8a4a01a254ec65108192a6626d8df28ae712ec2b6c5730df615b254bc04311da05f254ac7670da6067a549c083152300ac71348bd8c8e22f2547c10f022602942704a8d80520f3401f4a8981160a1209ec59702792a1e261852e8bbb10ac29a45db8026026404d83950bb617743504a858a0e1c2a541c34506861a8253fc2511dd529f6214838e94f708c409c8f1894f33b843af8044948f022c1434a43882e1f624f9c16b00d10a06188828086370c6c38549eb8fb611124eec6490c75275e3de8306938b16242d849c184c20a024dec261050926be1e680ea935305bc17b49a78a0a1c2a001c2ab04a2016c3cb89a7000607e24d3c2ab02a603da4d2c25f050d266e1758068932f097c0b78ad8932b05bc465498d8cea19cc2c7863a812b0254063444d82d6113248ec5bb071d241e009838c91fb05f402288ed8eb61e2244fc439113d233621a8394919709b472348bf886a0e4a45ec5890c7522ee3ba875c9153163c2f348a78672228621a838c913f1ca443544478fb6111a44ec0851c71221e2828480910700540e6487388520e3211bc54702f908d611b82350e1521be18a870a90db1f6476e486b84da19d2434c471015d219e17b826d0e5521961988384847b019c17b4239847a1c1c11c4861826a016242fc6490e15215e394826d05fd213e04981490eb21d7c02d878d01ee05ec153830305ed2136325823e867f1bb43e18308867b0cfc19e86a09097106422048478e6a38d2422c3bd0991210e36b8f009083105c7c6483f8dae3c0a41ec6d71bf120de3728e60906b1b7479148318dae3a9a417c6e51cb518ae36c862a8c531b6431446278db2189a26ac6db09a9133e36d84ce8b4f1a942d344778d4e11da23ac6a708e91c4636b8710855b1b7415644d38db6134a268c6db09a120b636d8dfa85671b7415942b18dba0ac2157c6dd055d11ce35384728e271b5c38947178dae1c5a2d4c6a50b51168e35285a28b4b1a942d2482790ae212a412c857105d1ff642b87fc8f5b215c3d6479190ae1e4240fc85710491e76433879c8f47219c3d1478390ce1e0a3a5c84f0e95207642788349007213c4014775909e1dd23ecc85f1f511d0e42f87428f8b217c3ec47c38f8a1f0a3dcc7c50f711e963e287a48f2b1f143ca47858f8a1e1240bc81f1039203640f880c8fff207c3ff47f7903e1fda40ac8451079204e4228830900b2114413474d90e61d323f6c873106d1f96439882c8f771eec42147e38f76205a3edc7bb0fd91f363dd87cc8fa7205442047a7907e20123c6c83f0f191bb643786ec8f3f21b4376479d90ca1bb23ccc86b0dd91e0643486ec8d032134340474d908e1a02004c74d00111d2e3a580088e871d0c00443d382920f4a3bfc6db1ed51dee36b8f2e8ef31ac474e476d8d5239a2369c6a90da51da63548e3e8ecf1aa47204765810a386a3a3c0891c6516ce35585b28c6f1b8431b47338dbe1cca398c6df0e611cb636f872c857f1b9415f472b8dbe1caa397c6df0e5d1b2e35486ca89031ab424044e38dc6138a31dc6e10c75139637184e489cf1b8c27344e18dc613822d8c6ab0b6116e635585b88b6b1aac2da45b78d5616da243c6ad090d120e356848288ff1ab423f44858d5a121231cc6e10c7118f6370863c8c6b1b8431a46cd8d521b32368c6a90da11b3e35486ce858b1b9416242c18dca0b0215ec6e505791c561a08e4a8c4300a47144533810a220a262c7370e1511361368f1a87b7193438543d38122046c07b413d8b2a005a09dc13d0e1204ea195c65104750c8e328840485c71e743bf41f386561bf4191417f8e2a) (ReplayFast.packedGroup 6 0x43a811c6af0e5d40861708b5c9b8306ac0e64b218db219045904cc792f619544c34b218af62c8261ac6d715a1302e24b8c350a7e151c6638471181530d661a8dc10a82330a496c6dd0db224b25abc2a516ad407e36b86d9130530d62388c350a82301a80dc4a115a13d7e4ba864112fd1f8620f87e09e53140c7944f338dca3d7a54bc06d152d2c963248b2494ff054c53f45ef8bde3cca021c073008523f603688fc9ee70ccc7b941f580de07d27ecc169153d176e21b85da9f57192c7ec401d803a3eaa113c707044d3cae3208f2a9e2f13ec78b4b55831e2d52507c5ef141d40660388044955f006c55744d588be13527b6c2511ed9210603a8840907b1a8c41e500f89fa403a7fcc4f91ff13f862098fe0a02b05a47e04fd580fa3f527dcc01b1f713e5e2848f969e2b192c78a45a78c82169a780c2a31e01404e16f8e8c90af05bc42b4b6789e22d9a5bcc08316f120be163882e9f4f1b8c372811500261b84089806507d2059c0024b178c8e2c5a26dc16909b539fe39a8fa6953305a454c462f8c5e39fa745c7351d1538161318e04a01f041c272500d820e138c34f8e56a01710e41338068a01310d41d7500385720ca2800c69305793ffe0ca8f229ff3041c7f34ff78e0a1be423f86910d9d3fc62f981c10c8a2da27f7c25d03b92186008800b039901ee03d88609fdb06a40ed4feb8b12191c2d94fe98866099c31886709cb71cdc3974d45806602fa63acd8f1b4618946a24bc5978a396c63a4a0d89fe1202505c083050d28265068a0b1411136e05284da919701e44654a81804a0f2c5404fe788c2138a7f2c16916a13f8e2c980169d4b3a943884fe186660f5a7b5c5d11ed539de0d88e769fbf008c1d3859f06b53f76324859507ca18d24e9c87f038222524e6c9d3139a12744f149d3893212844e9466f82d60bfa336c66d00ce19ba7ecc20304753f5e0c682cf0e720c9a7eac2251fa700c402c4f338af23ccc35d4fd18a120512021c12100853f3628284849f9313b422e84729f8f1c446fb86bc91fb006c47e47518ea21ae27e0c4dd0221157e2af8fc09f8707242db4fc18ac61c2a476c12100da23b25e2c12102362f12021c21d00853efe09a870a88871f6c2214fbd89f6102a57dc4930ffe2bea7dcc1211f713eee11480589f7301b402240c98042032247ec12111f92f2e00d806d17953ede2d88fb18d3612127d5c21d008d0c7e2c385b086370c7c18d4fa996ea1aea7d3c6af0d953e960a581809f4713b47614fa18d721d3442847538ea61ae27cfc57b0c8216927c6c5870b6531ce30a86130b0e16da2f4c5790b4517962f4868f0bc92f2e0908f8c97872f0c639811f17952f0e090811b17853e661f386349f2f194402b840e9f2b0b6c7464f8d808a22ee45d80ae9bd313c42a5476d8d5e1db26ecc2cb1f1916a632285a89baf193c3854d3b88b611ca697cdd71a7634bc2de8d3c9baf37a46eb85bf1bb137a62e085c31bd13e4e16f8e8d1f230c1c7c7c7c310f92dce1688b729f1b13f4083813e9f1713f43854f898b0e179a7c3c6310c6617827bdc69b0d3e06ea7b3c2c9057d03260388155023e132c02280c91ecd3de627e81449ee7104c1eb83591edf1f243ee4f6b886e0e3a33bc06100be1ca433b4f678122047c07c44db89b6045a0d9c1b303ad1f861ec865b0fa61f827afc0591ea30b2c70741f5848e07d27a7c3490d413d2e19d8035002d028605080c69e8b04b45a84f43806616da7a0cae70d713cf60ce84530ae13ca616881411e522a9279dc3d109c93ce65718f229e6b1e6440a86269e67214c41185a29e631b94163870a9e5f1acc3954e538e7e394a796c4b30ea93cae1a98f258af6168a791c5030ae13c860b08e229e3f1b7c37081cf04da19ba78ec353165d2d762788b5c844f162445e82270c693c5e1f3840c9de7161c7794f158b1207f431b4f138df61be41f0840a9e1f13ac28884ce9e170b443288057047d3c2616f8308966312c45984f079a1e347c3128d289e071ac439e86cc9e031cf425b86ce9dff35145f182191aad3bde25e86ce9de7181c2d84e4789e21a9c14682e11c8d2f6e10e8bda8b5307042d44b23869a2c8a712ce250a953bc60cd832c9dd7113c2ba4ee583360c9a76fc6530e613b763fb84728d031fdc3404edb8a12102a76bc52f0e613b56329871297f330045fc811d174d3b4635182e110793b2e2bd85a49d87117423a4ebd88c2139a2e5c5cb0d41391e36e8e469d771ed43d542a185421af40da885c9d6f18841964ea98a221342753c18d064d3a760c781409cd7209c43b4af995f21e0259acb3508e539a636d879c9cc31c241964e5b823e2f32725c25d1d59391e32181f110c61ecc15641b7836e06e43504ddf8dfa1bdc377829319a31a840dc8e568347068c3a14cc799a214fc2a38cc699a337142a18cc4999f33446ef8543199d334629f854719a139060b080689c7f021c71cc16300d138d621b83929c6706ac1054e2997c6006c6114a0f8bf6283a505c5f50bde282a632ce010d75169e2bd85a698c73cdc268476198c631942df8c4483eb0864021876103e9389e12f82f69c4b205c3cf4869804221a2711c26500d1388672c8e1b8c9218da6fdc08f01262e6a6fcc0a3022d2e5e01b8016972b1cdc3954b9384fe0b343288051047d2e2e32685b69713091c0d2821703ed)))) (q (q (q (ReplayFast.packedGroup 6 0x130451051499b66451e008846b2239450e73b8a07a25a0af2502c1bb040a01a24fdc9fb140a281a510c18d027e2dfc07549fb9442128c4fd4fc38e82441241bc5090c9a0b2c41b812d1d3e102a50bd1430c9a447c50b4a078936281a50bcfc3142d45165bf80c700c63a0a50bd1050a1219341659095228a014c349871d142e0af28a1d11f228619347e190690d6a4516284864d212a4514029911d1b65280624f8a00942f285c1028db2a28b0b2c34d869f08d616dc0818836a28719348a18fc3802a003c2c58fc2a28719342848f0d2129447e1b8911ea283260c288895ea27f1a8c3ce4947893e12844a3513d8942258a894c431086642e288fc5072252447a856c0ed215944ee36d86d912bd447e283911f21e944e62188534a26f14542868964a26b1dec4c3513382c204fa300c601128944c62fb897aa25f44b415f50ad8a1642b26d9c2cb225a005c65fc1031cbd32ee65d8db30a8e32fa65dc5410a7e32ea65eccbd1b62150c6da512d85260a5400b512b831601e40a25127857e1a4c89350ada15a4482525c6db0db2292a84ad0950819447e32684630a0e445c88f83e91cea103403f8456a23f141c05c84870d3619342d8911f163944a623090f4a24f1ce41768e8305824496133872c9bbf041c88283e30e36377a317c2bd0c5e1a82891c0af110a05f2890c73905da1cba88fc0611519447635586e50526163435050fb94e6190c4904deb8a0e43ea584c50d161237aa88dca710c86247a88cc6050da1445e28380b9096a121a88ac1910651436605c90d8a22703b415f51118d2211e43654f919f221c4a85ec5b1217a16e2887c6431219443628c8710a217179c2f19109886e0e32883c06302de3a0a834c64d20d14416355864d1ea13a9628a84a11d49440e72681c8a20303b4269509b88be426a87dc4b721f5293636b86db149943fe85d8068a19f12fc3b450498d621424083900d07c60f7c2718e771f961a6c82450c98db6433a85cc73521713fa61638fe90e72432287eca650c8a24627a3c6bd0c8a3d1a6efcddf002d43ee05c8486824713cc09150f988be133a87bc2df0ef543d605c8484a1e725e48258970a1df141487750f192ca13ac4b750ef80a60dcc2074e5f9cae397c15f50ed92ba13ac4b350eba1d6224c277895aa1d713ac27988909b731a8c5684ad78d462b5a1d5c3ab07520e8c6dc50e98d3a0af2873c34d21b5429e0e090a6a1cb380435c50e385be21c42a2853b06123e3c746487185be1af484488510a7a21c2870c1771e112c3674680ed1619437e16f8e18a1bb09d470c504b8caa42d47648712942f412c10648b1916213ac27788b29163285c27988b0a1b719046328f249dbb19143ce48299e4a3b7441448b989ea22e274dc5091d35428e85186b89c9f393c79247d78fa61f5a86cc18d0289412e2c6904aa1af13b42788a36917313b427888b89ea31b947a850d5903e1f02869c6430f3d434632a8710a19f117459a50cd8382380a865c4ed09e2256a51ec4ed09e228f2864c2ed200142de38286f9097a42da863c5150e21431608582f509c61a443974f278af23c9a861c6410c862372860c4a712d117162c086550b892c062dc85b306ea2c0282dc8170ffe1fdc22d851520b542fe16584fb07be041c80684e30d361a7c41b82bf0b6e0fd40a090bb1e4142f634e88369bd314546f44b358d4e2cd285dc04f03160502795c5fb1e5542e6357872aa16f066c2b7500d89fa0b2c8064f4f868e3d3a85ac5810caa189a859c6890e1542c621980688f0b05dc19f430b8f0a1f0c0bb82c905860af407682d5024a0c2c0208271047d42be1a48598a15b1a4c41750ab8bfa25ca800d0010e5d42a615e81670221429e36c857b0c82169672785a49e6b1b642bd86411e69429628283eb084e11fc231846107d12ba63728ae8a147214c4048deaa143109c22b509f8d6217aa84ec06107d1426e28c84cea13317ec4a250978a32210a84ac3e9084e103a849c06505fd424600983e895ef14141b98af6a11f0b345a9508d85ae40fa845c7352045422616f903e98e731cc2dc508784b6084a842c0110026084c03383e8a0d7018c032906a961320245845083810a00fa579c4a715e61ae2840c45100d141fe354873b0e153dc67b886bc95931904564507d81522dca83dc2df0e2541e60c18068a0ef0d342f68f24a0eb0d241f44af38a12214c42d87f1102e2bca839c7371e5d41c639c872aa0df1acc2f5506d837206ac2d9506b842600541f4503ba07621da502c4a9140941a61b58ef282eb05d474c506782ca02740884fe985da3fa2832c6d71e91418e302858720c50c7e302831ea0c71ac42f050618caa295a515c6551455417e32a897aa0bb1174787505b88e6124c1cc8548a0b314547c950578a3235c282ac0771d31414e00781cca0a31a0c385504f84fe090a7f4c7391fd12d4e3548b528b8b0e042e24827904e20ec315504d8a2a152a825c1ab0b6d37a63bd8b631bd141262f585e30c120e32823c44f097215aa822c037081d410e1b6840ea0831dec4c1503f95ce1af281ec375184b071c2db4c1d983a30943878c20a077215435d50398d461a9c4ab503582ba01a2819c375081d40be3da8deca05b1b5c56b502984b60a1a813c3c501d52c863528b20824705dc0914fe98e621cbc3598fe8a04b017c02e82130022) (ReplayFast.packedGroup 6 0x1b642bd8e0920c30a2c8255033852228c418a8a5120c229343529032a0c3041c27e904b0d3e201e40384e6a097041c87f4e018d7238047654e0b8d4a382a766d11500d128f67a190a6944728f45114ec988be14646318e8c997f0b2c0088cbe9cf728e42768a1e9cbf014c7e84a1b8d3e43ea403c4fd020e0b2c1f18ecd22591f768308a5e852325b418a829112e91d5e28390bc894b13c42758a1a85231d5c252831505221f7489b8807164313ac4b048078d4a1cf41658a5110860b5485d47dd8eae0a4425282cb020e429c34d869f08c20afc72b8e7703de0bac16a86a90e7a13f4798863f020e1a9473d8e2307be403c2858995086a210c84f84f112a6417c76442918d4a1d5c25282cb203e260c320829112ca43c44318781100e1fcc3bf8509031a43cc1a8c0ed027d0a464c1857b0c82407c35282cb0986041c85384590d3e118472b8e5f12b207bc0d084f109322cd459088631c120d441ab87ed0522412c3a5841f0fba0f5a5b2cb651d1942f6780869121f542ee1518ea69d93412c764871694a3430c87e49fb8efe29423abc31512ea0c5485e84a513f644d485d8756a26b12944c350fb817212dc24050f3815202e45b38958a1770b7c49c47578d4a285c4b087572269412e2bd8628947f13ac51f475789d61d5a824c655122933463728cd11cbd27ee08384a50596429c34f914d0596041c25290a70d3e118427e90bb057e0b5472b81ef062a13941e8904907be3c8409f80a912fe27ec87984fd020e139405489fb07a2412c2788b2093f743ec5ae89faa29b441c59f514b89e228928a2c69f20ed42f632090fc9c9f1b64727504b92b2254c8258950a0ef13f408382cb167e060c8839076a14f041c1658ab7160a0f7c8838534a0ef139456dc3f90281293627890bc903f2bdc1b1912c894b1cd43548f51062a2b6c526863f227625844bf8975128a238c27586a5215a1e043fb881f20ee255425283531f91293639a86a91ea214241658107224e43fc34f8a4d156e2c1416083f90a560bcc0a0818b00d1293614982b714992b6e4bf87350d523d4431f831515b603b408384bf228e39fc2f686d9228a1a9c27890a71c161dfa8a4c1d30b8d45164a7894b11ae1a94275877f101a42b2741c7351d1610e48114adb8e6a1aa47a885090d5e0b2c25f8adb0d9e18248a2914722921cd4165914d1d06018c179852f20453a0e74182f52295453614a8293225245341af836d002d4536224869d0d3e14242038053225a0e1c1a5514b8a5e19c485c5149859639f2066c0cd01a204fa8a3c369222d451628482cb21fe1a7c55b83f901c6050287fc509224e0b2c72b82bf04ca0bd487f51278a520f7c272511f886214ba840c44921013af628381071d7941de25b8deb20ee39fa869c3532191429e4ae90a711b123de0e088f69cfb1b9472f8e570022005423581b6949b39f4745462f84d606ca1bac6e50c5d0c8625f90d2862b29344b6897f06ea041c18a91050e6a0c8436386050d8a182c3368945094a261c82f8d9ca1a7182c73f50ad8db2434a80bc6bd1bee1c4a1bad0ad06e93b5e80b83d89acf10e42974cd98e723b5a61ac6b30e5928063df8f6291ab1a8c61a437586ea0dac390864d062a182c5004375862a0dd446a8605223e4414362896d12aa261c4bf82830cda417c4a284a51ace25264718275127123564b6911f12aa449c1a68a1712c213c422e88d5094a11cc3f78807129228140768320929343ec86448d589e21a9c46a894912860c84321851101da33628a1c80b0fe63f223b3c4bf05461d9a56dc76d15b639fa893c7210c9a280650085b081b3036436750bfa25a2cfe72b8b3f057d42f62758a18a15b42b418a4adb81ce2b6a856c73522090dd639e91048643193416590bd06ea0c82819c9530db2406a7e1c0610a693d0e17691269d530bfc7414a758dae1b6453a4e65815204fa3a9c7531cc939be21e850b0a91379e3a187c706b5377e26790ad09a5002607b8ee10011358e73786bc99b3382c5104a4da23e2552510c45d1059285e36c8a4c940b11747544a018b1a162c6d9432185960c8432685b10b660d947318db293f728b432188fe906f1424326805320651c86284864d001e014c1ba90948e3b1d4c23b43218d3a163472f431b85960afc1498db2862b4414284864d05960c54083831b06421c8415f869f0d3a0a542738ddf00a60dd47a1814286430b2c18a81070636441c284864d0a6a0f7c21a843906422adc1b2836b06ea1a4434d869f08d2005c72b8e7720da17ac309432188560f7c202431b8c9a42fc80743158636441418a873905490c6e18a8a1705960d941ba9105223e0dac2d584c11b6600448a386b30e361c741c8914518a236642488d84862b285c18a832106ea0dac1b2864d225a36cc0088b01106e427426443158a5a447c50b836b0b5613041ba8365220a142432682cb0d561b942d7874112da44dc6838d99062a0c6c8a185d59ac6078469a45ab93f612642508a008643193450b836506ea0b2c19085ab1f8644142ea8315057a1a7414981c90b65175628482cb144116ae8368db28877378466c85431bcd0c8616585091f8614b450b837506ca44142d585af22960c8418a813f028a450c07f804f07ea0ff48a486930d6a173c2ea843b140a36ca8a4d11f2291452e50b82cb0a123f0c510d11f06d6)) (q (ReplayFast.packedGroup 6 0xd26276845d06911efe14882cb0a061b9483f863f051625543df896108ba13b42bd86d90d4a38223ffc44f12351fde2908b048fe70a443dfc2cb0a061b9483f869f020e139c1fc8e9c8b4f1174276850301da1344563850b07a215b4094840686932cd41a98942862b0d242d383148f3f0b2c07f910688ef38b4388431594e229dc53a890f0d4a0b2c5188477149e13b418a447794620a4428182cb020e0afc72b81ef04ca1e7c2918185160a403c09f814108b20f441f880a9159220ec3f9847706a615cc50945a78522169c0ca880d0ffd169e3df87f709da28b42768a3313a223fc28c845f140627fc80981c10b4d280e14888158a06063c46e44b98d6212e23dfc291102a130c3df81950fff1ffc07f89d98e76140c5aa84bd139f14dc4b9c44b0ae91ffe14881950e760b2c28186e520fe050420084bd0ae91efe40a8a510f7e0b2c352829112e61ffc4ec90d3142125ce36d8315145d1efe165829114a220544b989d90f7d1ffe22e84c30e76140c165844f208e23742858163167e14dc0768129086213442038b2310151efe22e857b0db61cec352850313ee24844e790ad208e23743ce87ff0a1605cc3df84951f5a0c224ecc6a50db60c524e7d0d3142912e639d84b91307182436549738db60b2c35283151465251e28c845f18c61c4240ac2910a0629443fb8195101a205435888dd149228645228a0308b6251a46ec73b09723baa40ac2910e7612f459b480d8596041c15f82e905d61e7a3fbc2910dca0b2c281907f20ee25823cfc2cb0522041c740806907be147c8074349901a0d243cf84ed14611e7e8258a4e8693412c1488cbf05961aa43578e7d0f3e0b2c14887370d521abc40a82f30dca0d24350459985960bd407f82be869303fc354904b05221b941a4835711ba246c2cc800d06f21fda4a3c3530be220a248dc7370a0612e4489c18f0ae9241617982bd04ce1cc2463c44f118d21c61e884d2901b20343578984901b21c44c288e305960a4439b86a9197e412c73e879f102a0bcc07f80ed14a21a944bf8955215a117c864880d09a60d341e8857c91bb0a4407f83570596164c6d9805311ba149457190751fa200d42be48dd8e6e1cac791866915c50d2619e83490af921c68258960902b0dd439647f78afa44a41f4479f81fe1cdc16586e50d2211ac19e83470afa1c9e1799125057915f639b850306ae101c094804f153e3c8a1abc453089601a218ac5190f3d0a460048a25062a00244b983570afa1a7c1488009062a28f4876457d8afa002418a87f70e4e28fa2bec3150fee0a4439390bb00121284165895d1596143422f90a70af91fde004831522960d5a2bec6d91226190c6dc4291a176002418a82910afa246c3fb457d852242ec0048315102a1c9c2be84eb13b2438c520457d902a1c9c14890bb0db2002418a82cb0afa190c48989050a2a128422f90a6902b0a4485d8009062a12841ab84f1145221c44e74357862a00241ab90ba8fef43b41abc35711b90a4618a8a51052242ec36c8009147e15f6351901a86af128485e42918fee141c16584611d950026004896b2176002482088da8013205434f80090a0e0a4424b8ae08523251c40a88e10c8a0a444c080090d3e1a947f1913b12be13ac5684009928e42ec00484a712a5002640a90bb128e1fdc14586a5062a0464153898311c2254c80f864509e22b7c4af914108ba42ac35e885310a21fc44048849165e37d423a8a050afa15fc1ab8e8d0122054c00449479cca2b7c85d82cb14422c844a34a2191b2128474849479cca2b7c85d829120c2251c5104e6595be42ec36c84a1149a43c256fc81515be0b2c34f810709fa399251ec2cb020e28f27f1c50705963b2e0838e6589ce02e4283848507ea050a668c5911fc5169e320887510ee208c3fe8ecb19a2169a3cfc45f0f3e425c40682d52226134240ac81512d6205446d90411cc943ce276845d0a322c32866c3630909399640a8e649c5b38b424a50a78d7a2c364298851101237d458684d095972b2c41750418af619048664ff980ea3a62565c0ed1595251e8a38946902b42ec250881521761a947fc88e10c8a13ac36d8ad09ff3205451090ba9d23141c275850d0d7a43ec42d80ed102e3a442a54a218c8213ac36d8a20902b3fe44b090bb21e60b2c08382bf1cae041c18a8a5103de205479dc4f112a9205616a84fd102920fe4298851107237d45648e8d07a2142c27248158e1a1b5c352879d0f3220fc43a88150a16410479d8ac8a0c344f48304ff98e4e2582668c39d09251c9e08382cb057e1ab42308ff9214e1c9c6684e018c82380287dc4a1159543362fe90cca1e71fdc4c350f18d46190456850c390a61af285dc29113092b7e3fb891b8d3e429a487c6450c82246a3fbc7f7121e289618a8a54921f42ec3fb8315144a13c4861890f0db21a8c56f50c3a1760c543fb8a25094e13c48614adf94a22b7a861ca65217b1a8c36c864315a142ee3fb83150522299a830c6450d4a44ec56850338f8a1d623fbc7f7143e116c732849d12d615ec32086d90d4a1af45688853219641844244e65852229723fbc31514a240cc3fb84a709e225fc712c6d914431a9456847f7a0660a4416590bb149613c435288e512c612644c090ad0a1a1fdc4068e2514422d9c0b980ed0a12399285dc291206613c4352898108b6) (ReplayFast.packedGroup 6 0x3a3e3528edc84ff09fc13e80689c4b1cdc27b8e249d031abc395826d204539f6359866b0e592a8e55187309cef3c3411c4ae795ce1aea733c3df09c138fe1308e3e9ccb0bc417780689c4b14842b84e0f82ee13cc2a54b7596ea1ae2705c5111d190136026904e9c1318dc70285ea9b672ad41424d818d221a4c0534d698b160d9c2d84d3f859e06545524ce588c2119408b49f98b1a07142d949c9939227e265fc161027532d600b8103225d136e05c818f096215bc09d84db0901318e0b08b3e97b7450c82e422183e20882598c0b916612d561b8840e966f085c1834b0989d62c224d5c6db0dba26aa59ac36708c61212591c70f19e12c8637e814495bf34fc5ed8ce495b735a46be870f1b012b460b782be959713c42a74815820a205255fc70b1eca050255ac25b04c218da54fc01f20312a760b3811694eb004455f4a4f8676005a525c6a32059292631281f6948b005400886e3022e3b4c0328a419ff6001251fc4b1090d28f628390f4832716240c94a3b8a32145451d49c985ae2722514c2db061128961f18404944735bc6cc870f1b39288608084e293330b7c4cc44a5894a288a17ec05f00ba0bf20c9c1930c6d286e13581d893330b844cc4a198202060c09f4a17854a366a49fc499093e24fa50ac45f0a323a5a508c1450286060c08b4a0d8a161e7a501c18302e127fe02b8eda93b3063c2b649d19ade354c1828cb4937b0b6c156498b85c2262a4cdc4fd0202139a4b1c7ad10ed255e281907e9287026404d86a0922712fc365418b831641e2482c5091539201e0e98e668327192c2c4863b032616c42d98037038a0cec16883f50a123c2c1308287010e005c5b980970281064e32588070326192c2d78905063e1b84355864b05a21d0470749058b12192c31d84330cea098478541938b12192c31d8205032520fe5718069009a3ca240ac46909c52036058813e8327015c78583e704c20a1c02e81931e51201e16882410476013481b47ff83a624aa3f9c16f05fd081610285890c96080c31d863705a2015c284903d1e160f941208261038a0a1c0438017020605023cfd03b0e2115f639286a0840b080c2c4864b0c76081481e83e522590c66174899a840b0b4415e910506323c2a0c2c127092e061414885030e7e06542b7879f0aea112c229820505961fcc148873f032a0b2c176857d06521a4c4de872c8fe714dc083880d02821a2c02984011e650fee130872c8637128c4a243159c8a2ad41ee8e48830b049c24b8315030a0a441fd831b0946250a18dc291092e0fec24b8503213202e48738486830b0c5409387bf05220c6c35b8497089e06141488503031e231c37c844f0ae61e7c165853700ce10c47548e45080a2dfc09682a5204d0c6e24b82910a060b2c37287370fe61ab438585030172063c18d84868fe70a4439b8503031e231c3dfc49d094624fa18ac31513091d561f7870a830b0a4428182cb020e061459f869f0fe5061614882cb220e06142b643fb968a1d5218ac2910e760b2c28186e520fe0c545aa818f0f3e27648a288148693126c4a2431594a2049c18a8a710522125c1a483fb0d3e0a2c3df43fb8522125c1a486d90ffe112c2298a310e6e0b2c825859907f60d5c4b180ed120a117c276850b107d1ffe1488737092e140c48943fb857e388c72b43498522140c1a48a02862b0a4439b8127092e39fc3ff8b550f3e255c30882f30cd63a2a093c291062a049c25882058dca0a4428186ad05961cfc38581950aea15bc1fd84010f3e11fc0a0869f08c2201c17682048eab140c1b4844f0eaa121c23189d10df2103c202813113fd280e1488599040a0bcc4ab49ff9c9215b24e8c5030aea15ac0988e49080d273e0f789d0921f041c273481f8d2211fa403c5030df2273c4034127862a243c09382910a060a9440f89ff16fe02e407549ff85963a3a40fc18f05210d2634f881f08fd049e18a82910a06286c093431b87f615d2093c291062a1cec16585030dca41fc48786ad06360d24403810701fe14dc033844b087210d417f8575057a049c73b820d141a121c0dc83692222427c30849d187a218aa4c0c05f00ba0bfa1a4c2910a060b2c3728b3f220e06141a4495f8c2a178218dc90f0dca0a4428183150d5a0b2c39b870b12be081434f848108fe2bdc1b183fb0636049c2ba420585221cdc28182cb0b320af44ab820504ce1cb4348847f15ee0d8c6d948078a06201c093856e92bf243c17a82f30522255e39b850306ae254e2b585750a4a2b8a487c31509620a42470c5f114d920fe70584d0900f121c1fd856a8afb0a4439f82cb032a0bb41948f43020e03fc15e825b041a003400a873f032a140c1ab8fff1c9215f44638378862b0c5441f8957100e257c36d895311c213b4487495792aa0c544c0895709da25824c0c807107d255e3208e249237097c17f490f8d4a3d1a41fc83f14a20c543528955227625842768ad0907f0c5414885030596041c82582bf1cae0b540f789870d7a20fc4bf483b85be0c1a1a4c83b02810c5618a8349130920ee281870b08023c8a40ac2cb020e2b6c27348078d3e0a4428187f3820e201a3dfc7f714961a944b189571302117c276857b1c110d263df883b05220b2c28186e520fe18fc40a8a2d0fe6285c1a48a4890770a4416585030dca41fc31f869f0fee20545168a490db6))) (q (q (ReplayFast.packedGroup 6 0x1d45db83030ece06043c38311173a01d45d482510bee177c3ec8419177147560d881a91ea608e28e9cb9f23a3079c5d251cf80c2020c5d291cd077a079c5db51cd802a0e328e5c3bb23930e34030803ea38f01dc22251c59d5e2e7a1a3c431068d470e1d99198a38301cc8dfcb9d2373038c5d34bf983ca07845db8b9f17f214cc5d84bf98b86108c03b8ba701d2038c5d98b9d05520e7c3f48afd070a0cdc5fc8489175e46e45da51bd976603a45d351bb89ba39628dcc14702e6052c0a48b99236f2e6c04e84dd207a045c74cc2cb1fa12fe61268077082a3a624f7c14d1d31173e0698ba68b97173c2e549e981722d424e4c48115c22d424dfc5470a7e32624ddc9ef17f1264e4c982d7137d26464f482d7137523ee16f82e1132123d616f899291d323d447482e111f523d616f82d711e926664cc89c8931f0b844c7519f8592467a510c4fd144146d62848404a36710c420251b186622e0a154c415055146be007838ea35b426431291ab8fce401c1ec51a9806a02fa5abc6a916ad469e21b8394a34b1aa41528b5ea3470cec1bc51a1897a1b2a8cfc2c302ce0af24fec1890add27562cf89fc9343268416b89d4a33b117c2494fb381261d643af805b0f1a3ecc07b519b81064666015803ea32f0e9c6e65195801a00541bc4e8988b6127423a4bfd8d7a3a246f64bc5978a2ff279ac50309892f265e490129c2b1a9479a47b78ca23852269c7b709a52f0e349869d0bc11e16279878491532f0c454484385c2210a8c9c11d02f911f623e8378a3232bf41c24b018c9a2c025a7c4b3169d0a5e00a8013052d463e32685b09f6314141b88fb11639463612090050485462e55b910709c143968728e969e5717ec79551898592089412f8e5702ce01a2766c2d11d99131636f84c4a30f063405c8b72a30b005c086912ea3070f7c28f84e0a0070b24801823ea303194413e827f06ae0f7c7224c258c9e0ddc612517f8b1a071458e517d89e61e72147c28f1dd145ee1128f1890d710cc435488392ce070446d4833806e220c1bc41b5836a20ca766c27f1d9945e60ca856ea03b1d6c7dc4e4f8c82393a380c7010e06407281dc021207545de2c78636a2eb14145a951739a4e315414e8d72a2e3163c32f8636a2df1ab41688a84868f0d1c26c83e8a2db2adc7f284e0a2d707fc16151698c9e16ca8b3c50506e211fa71fc4391c7d459632f90b8a01f0f9c8075163887210c45544ad182d22b428b0c6b30cbe178a7d5c1d31f55457e00a800d0596281a388c5110e2145762868e709c5b116c3bd8515093238b2891c08f0296448a8adc4f70a0604427b7c7050e1208fa1adc33307b23dbc1ad4a4194820cec0024f2b9e5612a48725159806a11fa742cd3b08b63a127e7c2e1051a0ab2637c64b04060b0415e869d0146405431d4bbf88723f3a4f7c9ef18de2efa8abc64d0b71455604b809b09c5454e283848493df04845df499393de0b844c95151829a01d43b7514f8cda19c421c872ea29b099c1094f2583a63c927c7c429072531c66388cfd1aae07846934c7198e2079c0f18d1298e3339c0f28ce098131ce4732872e980b14142434bc99f1e3c225e3c6a709ea1e725e0cbc1023e046c5e44bc19782048463848a9978e2eb2339c673115219d2601c87317ff003c01f4bfd97662ffc08e8c0897f72fec08e8c02978f301408e8bfc977f2f1c08d8bbea297004c0635143873611c44574c6f823e31ba2fbc5f7228525de0e089768bef17dc2fe8a62a28b00a4881514394ce17cc5365141812603e289ec2cf028144ee0db820aa26b059c15c8a8ea24f130c0884f5784aa1f621d6c3ad1ead44960b68094a22b05b405050ff89fe43fa889c28d055d441e0b4810ea1ff12c42ba50fd8242232287ace9f0ae943c601481cd0392193c2d8495785a2192c4ab50ed810a0f2c22b8f0d084e1032873c73b0ae908de03a8236997b32ec65e50e38b0e18142d950d38362098c0eb4f5381063d4a864c42f06820e52545c08b151542f61308fdb0ad10aa61cf82a88faf1f5c32d50bb884a10642a4502d8c8e40b2856c3e7156d42ae27b852109c5429e13581dc9667143459950998826110284bc6f9063d39ae7358e8c96a71b843248b52a0f30b844d65077902621e278bc49d1e2e1af283ad12f013a005a830c5c30b7e362282ec20703f60a42827c15d01121d227dfc15d021d04de09b8fbea0970e5400a81da957705bc55d5047810215d20dcc20f041606e431a503d813a405281dc331073640de23883589f9718c47e5502d8b1218da7f3c4f91fcd409e25f8846a047348c14e8d6ea03f163c56e4acf8d261a440838b0505962b3a80dcd850b82348a80cc07706193ffe6ba85c31ad53fee08382cb057d3fa61e8863495c3141c5704fe381e21dfa7d6cfe909c13eae146829e9ecb116c2494f478a0e39e2799c7b505593c9614682d7053d3c5e4298eeb8fe234ea56ac2c915a93b7656e820321d12b763258adc9da70dbc7794ecb8a02411a021c01b0085241602b890491bb140446e490f89fa243a754c4fb224d22e639f8ffe916322e44584e9d8ca240f274bc6411e492c763268b1c919705bc4654e9185923eaa00ec06f00393a063248f16955f01b45574b3d8e6a3a0240ac4fd102927e632789f893571b5c4d54a4589f22cf2204c6e51489101e2048705080d) (ReplayFast.packedGroup 6 0x175c35880c5079a1302062c45f0a322ddc24a829d1a69030e50e90f31469002600488530bfa1aea004cb9d0dae046435187b51756287c004828d05c2127422d86bd05422ddc80b884910a2031406185190af615fc3d4829f04ae3f3c41a81f705c603e2004cbab143e00245ce8693093a116c35e829b120623bc28c84ed05962c3214dc49d0fe220245ce869305a2268c5d3829b146f14644ad429b893a1af442887f908b61b5c351869316ee125414d88490af6435c5868a369347116c4d1851909da3f24267834d07a22412004c6b30d261a4400482d1173e24a2004c8ef174600225d5cbab12992eb60f88fce97571ed45ce86d7093a2eac8658e8e9757142410a8b9d0d222e8c5d4829112512ea641a82e101da2c645bb4ba7a03e080c32982bd05aa405a5d2c0b116e52e8e32486b30d2242b4585810117412e7e5828b9f121d2e868b18534973f2b4489c4b9d8d66297a5ccc16f0a692e0632582030c752c861f389dc950b016402f807f1ce60832524c07f00b1290e16586e50d5a2a124ffc65113fd284e1368e4093d701cc4f54a0f859e0ca2504c6fb164127ce0b38cbe8fab01d452147d186663eba3ddca09141e284a3b7c66d0cea10cc31d47678596014c65a45df8c922aa20ebc05f03ad0cf60d4833c87170e5c38a43858aaa38c2140c6511ca5098e8698f3f048107661c285bb0ede07642ef8ba483b31dbc0ec8bb913e62edc140838b176210b4131438b8ede0e142dd838b175a07645dc89f3176e0a0420a83a10f7609ac03484330ece2ebc3f4833723211dbe4f98bb700be020c5d2876f1742079c8e2476f93e61f445db438593e62edc3b78ba1070a1f4602f806123b10e161c58bad13e62edc3b78ba10b8207645dc91b9173a0a043dd838517491eee5d089f303ca2eda2efc38b175a07645dc89f3176e46e45ce8281070b16d41308ed9050e2ec40348baf06063f1420a83a108720cdc5da8385029e150c3ea878d03010e2e2ef81d917720e2c21b803d0725177e4f98bb703b22ee48ee8ba50bbe478a2f2c3a721310e2e0ec8bb923ba2e9421b89f3176e0a04131c06904d6478a0ecc9f3176e098c1c585bb0b7e16f45d08bad03be2e8c2e78bb11f8a10640ec8b9f005206a4756801700be0cbc1a085e5175e0e5c8d641d993e62edc1c585bd175a16fc5d085bb0f76017c8e781d88f7727cc5db838b0b7616f45d685cf176216fc5d081df174646e45ce82810bca0e5c1d983bb17562ecc2a391ab085e3fd48e845e5807e2e048d745cf810a1eea1c5c38b175a17945d08bf9174a173c5d38b99053a2ea412f8f7c8bcb17943b7c9f3176e3fbc7f691d28bcb0e2c5d6842313e62edc3b78bb11d3e2eac1ce8331070a2bf432991b9173a098c14085e50fa2031c5cc8f3f21a63ac40a58ba517462ea48e091d48fa3194c4f9838b0bca434c3e849eb849a3ae23e8c9f3176e1dbc5d88e9f173e0e2c5d6842317560e7419883850fa23bec04282811746474c0d28ff504ba109c5d78285042a29223b7d1bd07162eb44f98bb707423f1421191b9173a0aa43f487db15fa0e1419b8489091a2ebc5da8b99236e10c48ed876e871727ac0308429085e0e2c4f589f3176e10a45d891b9173a10d45da854314ae15b41dd91cb17022e821c5c38b2332101a4f5c9f3176e098c4f58ba503ca079c5d08b9f005206a400b8339068a43c24f5c28101062dec7fa89ea93e7173c5cc89f3077a2ffc5d385cf1732122c70f45d9877a17648f4cb8107252ffe5ff8bb49db310cc76c51b7973a0a040a78149236e2ed2432c415073221923b3d1b9173a105421c8bb50ece150c8e34f1b8b1216da2dac08b1e35098e2e78b99174e098c2da8baca3cf18c48a649eb9742173c5cc825f13d5479621585550a5d472639484c69fbf0c0c42b42639fbe16ec2e78b99002246e45ce814b23ca2ea414e8ba12392075c1db8263176147968e48fdf05020e2c1de803d176e01a412f8269174a478e0f28ba0a393004c00591c8a3c301841c64fdf80260e542e78b99086a2ed4009848b1fbe0e428ecc28103ca47628efc7230d4146ae20c8baf23be189419991aa9f07053c7c14dfb84b637ea8efcfc5175e104c21f51dd886e0a0476c4f7d81063df278dc2611e3529261298a4897ff22841a08339080e22840428bfea3b70a04122824d23b32dec5d251cb83c607945cf8621174946fe1dd87149fbf0eec5d94fc580ea46fa140c2811742173c5cc8fc5176a05bc4f54fc5891646f270fc0e9176537ee1118a88951706dc10949eb853a2ea2140ca8b21a62e8c03181d7002a00340ee805d237200fc5ce839713e6177c8e583b705022ee45d98bb11752094c20c80750a8e27ac8a849f39bf62eb22dac0e9091a2eca188c4ff09090a060d482690b26005400691b9007e387c5d685d923960e2c1d98bb713e616d407583110502474a70fc01117362e646fdc48d23792e6e0b580c68f770edc5ff8e1e8cbb0ccc7ef426384c62e8c12e8ba504d62ee4122806700c601dc20c876f1dc61eec77a865b0cba1894386870f175e2ed429b84c309ba2e6c6fd8fc4a3af053412587d8a3ab094475c4ecf950638725cbc3411c390cf619e8b969517173c5cc4767873e46f2188c00d036206a411c8083007e2e8c00a91cb1d9e2a2c5d98bb1174e038c0698b9d1732151c0a591d5173a)) (q (ReplayFast.packedGroup 6 0x239a8ffc0b1027547f66d190611a4d415620c9054a17f42fc17c4e3f8e5a38fc3974f018276051427e8a9c94ef3c0453b51fb8e720bb450751f9840640b262cc489091631627e9c40b1fa610128fbc0570ca24252467c2d1119d47d653185eaa3e708042cb81baa3e312d45a251ef9fd60dac30951ed85ae1ef63de8308a3d7184c4e251e38db61b7449349d785ae275c792488b9266222c07889229c9f2d8c75d8f24905b1a9472742af8f6a2024157867f105947760b48112a3b72ad45234d61807e020c0428d60a3b30dac4e2499d85be26728eac50b1c1d474e2538fa2a3a3197c55450ed9d3e43b28e7c0810991472e67c8d5303c2348a8e2c581229147061b58bb4a37b0a9407551b98a1605cc5e451b78c823f128d8c66315513e6e7cd88ad85ae0b8445651af85ae24c28d5c8351245464e36e82d7067d4646036804696c70b5c889489389e2224a4c8cb63202509562db83b10b65094612a82511a1d23ee47d8990963303b458c51838d261a2c34c869f15152e6e04f8b9a94a7197c70d4a3b9476294a86ac0b30176005a799c149232102260448f32a0b72fe486a449b8936416a154c075055131be1648c6e8443190c110404d859e01320c2c59b0309049e2cd8126824b13cc09250118836404276cc08b1db13ebe39f8fae850314041404a1d8dc228724e0c08b1381433628290cca2c313dc8c14b4f8a0a2d3a5dfc729177d3f2e2c7916092af1b844ab4f3d88663f2a765c5011e793afe39d8eca961b1cdc58649c58c8e27120b2c1651d7d32d61658cb49053190441444db8a06136a512c4fb1449231e28088c6943313f450c4f43858e3d0a502c4ed1409431629590c49e7b1cfc79e42a189ba0a8274ac0331d2946460369192a13f184484f8614a2f314042ba86f90809392626e8e48a2df0e748d851398a021934227836b0809447e1e583c71f2d43ce13481dc964f12d459350d78a92133c21e83d1236943567a882908f5b1eb414f50cf8a2a41e25b1cb631c1d3d463288f5094f31ce453c48438a2a210a736ce6d0d79432e0d5914c899b1ac48318f89099a3e3284cc4b3168938c6718842b00ba14d282dc4f120b541e60bb8bc8a0cb3fc486a8f6286c30d8423f503f8a021312761c65122dd3a1e2818e8686a3117476184d101520d427e2c6a320c93ebe28191789e47063c7914f998ca22ba26ebc6ab1bad3df616b9113023640fa7a4c613231d3cce2168a129e371824867403186f200c47224f0194da19545384efb89f619341f1836508193b6621684569dab0f9c37d86f90c7618e434d871f09c13ac675880690a563022758c5290cca41c2756c1c112e9390612182390592453271cc63b0c6a387e13386749c07141423f447d806a11f2541ca751a890a5e14b8a829bd3434c0ee8269057934d610481ba8d03116c3408b66997f343c1558d1897ff1abc7804af98d4e2be253cca790e5d1ef63de829e97f319247a84bb98d463d225dbc1bd03d12ed63238f1a9767124c31b4bb18dba0a344244baf904a4522220c41508812eae24c8de8975315dc76a863696ef2c84514c69b215914f616d88d50d7a2ddc42e853d0f8628a25d3c61d1e652e8e283814502760b2c6724b9f829605f25cec46107ce45b42424a858b122c843268f1b1d0206ac017822915092df62e990a6961b1acc29286690e552b861b5915694f31ce419383251c7e1cb23e8c41f0fa10866020821915bd298e541838c94c3004400a8b0106f128e639f8f30946f1acc397486790ce1cba4e5c2d705c2272a442c237110a21a213dc41d04f528d6019802f028519e63c086790b4506d67d581b522912876325908e943716c44e2858b2129238604b81108f7718ec1fa82408bf728ec53045f58f7623842fd85f514c523864708a669347148c510496b8c923e62140c6830d1a0a02108c015041608441338fdc92cf129c56b4903803e01b408e8a7901f123be36e8db88fc3192c10182c90481188e33c8e028c0f1bec20745d789fe15d22bfc26b216113562188e3889271be4383832485c7113c71d42bf94ae144453742b38e120c9a150c169223d0a6e50d863684af0b3c163810e818b0da460240c38c9e16da004cb9d0b761a4434980090186095c14d82150522185c165845f0a32031435e8b771f8e214c42882d505ca20243fc82bf092603b426a83370fc10a6e359829b1471095e004869111b603145ce86910d261acc061829b12b614640048b7705be461c49a40c3936200245ce869105c2030c5708497146e2dda061c0090d22030c062c49715c1030e00486910a0e2e7435e88530f6a2ea2004c94d0d221a4c5ce80c30d660a6c24e86bd10a237d400480c51d1900265ce86910d26030c359829b0a160024062c2e11361002606184fd0d22138c0768b9d0d260024359829b12ce24a424e90170ca61af442987b508b61b5c351828d10920acc0f78623205a25aa061c009173a1a4c0628a1d146a127428c86bd16ee41e416580c2818b031434782570c9e16c41a6894d21963c5a12bcb9d04ae253422d86bd10a620244ad90cb0a32133c7e38b7d07a2194c4948b170521095e35890690b55031634886930d662e740048257018a256c14d84fd0bda1aec42987b5175226c214dc2cb173d031635984c30a5a031212bc6b10b5612743038a1c818b17b435d88510ff2) (q (ReplayFast.packedGroup 6 0xc9a478c6dd0db223c2945c365231d49d60178033028925362c38f890672442a449c893111e13cc4a64e7986e2463a646c5070bda19347db9157016a32326b4c5030e7e39e266bc64f1ca521be1b5844f2272271472c83ce861f0c3c4374c8d8bda35a435585b10d361a54347927497df2fbc646811d19ad0a6e0ef829a916712744594b4986e22d248b35289a39e03aa943c5ed1ad20dc47db85b10b1a4352942c06100ca067a941c4f70e1526de36e89b6a1b30b3c86c41b9837218e2841c0eb004e420a2ebc4b10336175a940c46109f245b27bcc2cf1ef13f0e02e8fc2a4ff274c2798882a4fb09c493b527b9dd621d22c9c50506e6120423f836321a90dce28284631bde43541b984868b23164c2c852798a6a05a427345918d36164486a8480a4ef08ec903823ea2b345642404d6389d614446b152759d2a1212449c4f5112549ce04b81149f2b14647ca4e6d89d639b2823c6dd1d1d284e0cc8a1288ab12ec39b89fd08aa411a924c4f724913b262778ec89d9b10e476652718cd619a403449b78db226da8d1c51509423f1a737c34d1cdd3b761648edc806f27fc7cb803723450abe1708e0b0a2203c41578874a4a71174929526f8a0215d2889c0570a1205023d9c2e11bea1ecc746850b222603b47f3526d8a222f22880c73f032a283a778c73f1de1272e2849100933b140c0c7813f02ca03aa330c6610cc601a24c4c99d139626224cec2d7133949ae11f8e4d240d3d1e3568f46a4d313cc5dc49fd8a4e27f21bac2cb06e939b62508e6ca29f453c3965047a08e01a2933cdef090138fe3598cd10d4138be02f8e2e862f1ce418b8e3ea4cb149c931c6710e61498654e81170a4e396a92fc117227920fe292852705de20fa1bac0b90a0e1cdc0c784b106ea051275ec3e71d79497639a86df0f6d482e357920b21714576275915ca4a30b4402b8a10a3eb0b4492849f39412219c4f9872e8e8b1d1411d51338d361a7c8fa4fad9e722b8c034807f1549254e0b3913289b7141c26d80b90962063c1bad22907fa15d214aca9902220a541ba47959f5e1e542938ad8905714847d647958a06254a0f4c1c11fe209d4415879503d139b62868e6ca4b7148458549538e6e254a5fccf9917f20612576caed17292a3e54784e4a4b3194472a52578d662c34604508f8ca2423a92ac4bd031e439a8a6c213229a0994396510185a2015c482814307a24402704c58f1c112d4e167850916a51e963d28f9ea4a72ec42ce8fc8a4a3194402b8240a05f07bc81747a58f4a20aa874c20321d22e02018c0311ce5227e44f82b92159227e32483e7164218e42c7889ea49f2c2c807869b2269493621c8534a26b13ec1f38b21226a1392925c58912d518b627b85210d361a3c270862d17292cae1658b2a965313e42308b28a49314849058b94a48f197c80f4b958a422e52922c4fb10bd3eb6890869109ee3eb28ffc65f1e5d403629087370add2c1608191fe8c53403458281ff08cd0ab63598a370e560b5432982ad0cfa18a2706c6db1c19490e1b18e02a4830ae40895029810e40a27fac08b1fe92be622d8af89dcb1cfc772523f9b0a348c2e18d9c9df31cfc1678ef886a313c42888350a47b192c31b44c58d5a13fc2624db58e7e066c4634b2d89f22cb259bc2d7166e37b262ecdb518b948ee2508e6ca4730b4402b865104852eae16f8baa986b1cdc61a4aff893a2bfc917c4f5245d408e276835098a3408c62852378d621b3a91accf519c2170c67f4fa188b63e82919c4ff0ad548c64b5869b161548be24e8d3a98d712446354c5b9b6a316a5e1c2091cad29e62308df28c5f399453c45e78d3a1a4c34c869f0bce18bc5e1522d8c2a179a915c6350c76099c89d518384ca460a7dbc64d06e214147db4b4d8c160dbc25986cb0df21bec5a641e98be607a2914c507090d489e04080e52332121a581c68f0d2212cc58145b38b1a06a42d95225894e235a911cfd10a121c1c2075205804e00fa89bcf190a020c8a4add137240a256a910d22117c201dc5ee522180de01c46a84de597c6048465c47a58f4a088266dccdb0a8e3792002c2fb00092f3e1d98ea2842f085c5e74f8d8c9a3e328f0c2f720e20c028cbc02b076600fc6f0c339076647821cec39d232d371e6e38dd30732378266ec1a9005233740eb4eb587323ad2764c0f11d91487e490827513ed487616482bc923f09d448f4f59882610fc7ac80469d8337bc2424eb586623ad26dacdb50922122c6d64db59b5e12346da4cdd9fda3b0466e4eb588463ad2760cec11fd93e0e03a8f829d8300a4760521b8dc61a84233c46908ce005a66eccdd0352486601481cd0b0e43c2760c1a91d81485e32882e2a4270c149095215891a360a909c9e70bfa27d266ec1a900520dac0e6444588321112666c0290399328e66e8ccd0b86328a8ecc60b23b1484604d8d44a41f1624906d1b11c71482e39b8e5b0ade02242b551a99a8a46a42db5209970210cc56e5207805e073252ec05d00be148417b8730849f37c452e8499146107de0d3824f03ed3e6e3258597040218da426c2c9040621322f2c0770bc922b602e806508ad22967cd88ad1149481628c896e9cdf39cc7378b0a934f1ab44d3520385da37de16382bc987f1af46fb907a82b3053c0ac8c3e99ab480c66a853f0875075e0eb803ea407150421d52018382) (ReplayFast.packedGroup 6 0x268609e8636933f00d41bc48959ae2314c14e8d249123019c75747a98c9a269a3d2d0770e251e0645f8e3521711dae0e087a48e3b019c782467984c219c232ccd8b1a5217046d144fd81ae3ada093c6e309fa375a03fcfb106e214143268b35212a00bc760917f00b2018403f83e91ce9031609380c48caf226c27789648c87190c44884ed111d190e27a84ef1295186644d84f512b11516082801681673ec458e80b301762bd228dc6bb10a6215441186788a2f1fc4929445989ee403203bc07712fd0b8e7d8837122fe071c76042999f463f2405489ca851f160432a9148824f1cdc06b88c681571cdc9484077824e01dc24b89a1112a12744aa40778c021aec42986d90f020a6403b889912aa03f45e340779272049c03b82990f02180435d885d0f86214442982e320d225546fa87f10f6a1b643518899128a2f1c27a845b15fe3a241aa834f1efa02ac49782c92526261c61f90130cae1964844883b0a361864039828f0e990b8e35585010c021aec42887a91bea331c4bd87371e4a3e6449742dd8c9a0dac78c82e2853301dc09389390532046429c86010d7621743e188511bea15141659293130e30fc80986570cb2422441d851b00e621b214cc6011272049c3c080770d6e1aec4288df5053225540c7864d16e602a405880b715ea116c38e834d1f2e2c9c29985b08533063c83488c70e6e331a03bc78112721b643008459112601dc5dc80fd8c86238a03bc2150d76216c40b88530fe21e0c44c896d12aa05dc7078b67245e42347a08f71159639b420b8517004202ac16e80770ed60a6477080fd024911663c081270c021164326896d12aa116c579495d9e1a2a4c1214781824e1e04258889589fe0ddc326837122ce0dcc522846325851e0609389390c021aec42d881710a61e0c28283710f0222644b68e0f0a1a25842308b2d0152048a3c0c3710a0a02e45668b2d23ee116614885448247383c58c8122824f180422c812725321b6432090db12aa11bc5dc412788b2180435d88530db2049c3c08895129e3d7c5e347818d76214c36c864112aa2f1c44c412792ea18044e781270a89116630086bb10aa1b643518459133e31cc8de8f5f112a128c3c084ef128a47c44ae51bd8c0211644cf8c73092e1b6432090db069a29145324c738d6e02e4639831a933f180435d88550db21a8c4cf831b06d24a6c7af90eb0f01267e24b86010172141c243834d21b6267a22cc45912e944ae05c912a88b3116427f84b10c021b6432090e5069a121c52280b914cb2ee452ac89909de2582462c0b9059246f486a44598c021b6452a8a5108b2231422c8a550522299222cca550c0249fc300829108b1295630092b912e9231652a92b111894ae636c86412572273e70081bd0c821aec42990e5069a15ec41c89cea4ff1b643208e0124fe2ee222cc6d90c8211645dc4ae785ae2d8c08d8ae6a4531b64914445981721aec42986a30af643941a68a3d165a11645d8892909d6249a961cf1921294b062588373a2fe0dcc8b352bf8962459a839c52120e545f636c917ca45319045dc51bd852607fc72b919f11c13bb626e81691dd9276e27689da86ef0ddc37e82cb09b544ae0c78b7298e7140c0c784bb237a2dfc09f86fd118d2c9e3268c7286ef140c05c84b1164e48a41bb912b007d2bce168805715e54af628690d6944b19341b28a24a57707bc7e752b991324ac44b652b796e640a691c902923e9421e1209087048502d605e80b515e94ad63488e5aa5673e5c52789fea56313cc56b48d38382234a945c64311f1331e663907b130d495603a9122a2fb190c8be49fd8e6e27f25fcc50917f149163719244888b01dc222515d89424572580d0cd16013a1e39f8e868baf1cfc2eb524182ce49028c1c50324a92cae27e8b2aa1d30b248744b038c162c0a866c58b25153b1e15b9182959b118c8664ab182922b340a58ec71561435e27590d695e713c457946798d4a19e28d6c413235939ae36b8e6a861713cc18552af89e2259a8d0c73b2341415612690549f67054c7d944cd8c0a133250dc64d1435188e3738622843309c410c4a61801a29825cec4fb1739475e03991d68fab053c3ea52ad81d231c24e4cce51391064e3258192939f47d44e78904a55735fc6c483991b2922ce25088b2a2671a4489952a985aa3d02953c16709c94a963008bb885eb0bd41798068a54706542818d3f012e44f24e5c34d139525a6165814492a325a42788950a5431be437e823a9e73148479c503182de40c279ccb0d0e6e41cc3358f38998f331c4bf4601a262180435b906916dd2a664178a990d414a7e3599248969319345a452878c9a4a1a551caa306514786215842d23c12686250896c933f128452a42db933e268416d898a86c337bc25a8481096a0d8486a49938216264c272869f15a1264e08584e682130b24009800b140e44bc0fd810900d123d647a89928bcf1a2c2f3529d89f64312445c88b235543068608950806700cc00b529b896a291294cc49d129d32361b88c8c8b571adc2d5529790c637d480982df0a820cfa2a2c97f11c624e42a2892e94cb299448889b90a8a279a14ac2c70e7e1acc1768f4310564484396816905294a564bf88e3125e2eb44c352938d56193481f5291a4c204042908866a51f3f244b0454583e22ff229dc53b0a8a2f22946c0db01c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188a639c02d12fe31cc73d8fd324a23c3a7e9cdb50f7d3c3e32186b912aa214c78e929098e7186449886dd124126c635291e30f3900b60168c730ca222644d88f0f0d5a141451c91b709e625b2787c6bb005a214c32086d70d4a3c3c449879c9e1f25540168edd9e564a424d8c899005a31cc35d864110a6214438686d71f8a2f1c27989551dba26c48754edd8d5a0b34328900d14a9382e3e28f8098e731cc471402d805a25fa639c02d208225fa5c9c6bb10a61ed43869294941b194c2ef49cf8e223fa478748a387ce2e04874869b113d13be1018ad524122e4c18c402d89de00b4875802d09de1aec4288df5114622644b0896d055e1c444e78e0a940b22c444c896112aa25b425391d30a22281408d854a805b00b41f38a0d0d362e04768892e941b1aec4288df510a61ed48568b0b01da142c41a8e8d0f3e273e16a86531dba24ba016c4ef005a163c5068461139d00b627d83e709de192435d88511bea214c411870d1fa61a6c2bb85950b2e2c2c2858e8d05aa273c45186eb0b460d345ce8c731f9a0b1c0169184939f224c451c6bb10a61b5c74788e289df13bc28086e10c92394c343873f059a37fc50689cf0d76214c45192919b6a2512451c7f10f672584927895489df1b5c35d88530d4a49443ce87b30b1e4a4445184ef09ea3b444928927252f118450648a39da2228a948c73f0a02192437082c71472269c3448643141b25ac585865314193b4635d88530f6a3b447e7865303de386a3d9c6d70d76214c35292510f3a4a4444c84f50dae1aec42986a50f3a21444aa892f0f662952948c73f0a021924370870d058e28e44d386871fa6190a928c64511c5198e101901f0cc64282927c3532521490e1498d34a46f12c452249bd83de26f269ac5971a69400632390009e8f1b7c7a3522b8df248da7bec5951ef92d36231924296072c0c5a652278dae4a5a907c6e1245546b62849250a3130ccc8d6489f913e493a52ec73714b94006033920e99ab035c9134a6b8a163352481c149120501f603e91888bd33a5c2f48a6a99b30b3c39c92ab0e5a3ed47f986831e6a336248bd0f30c1e245c6384c6f840631bc80052c983e224a2468c8d111be235c14685791f431a8c24e8fa0934745844d149cf8d5a273a963cad10a694896170892e939f1b8432589ce8c47188c5dc4a698bfa29a2860d22516d24302912c88303824892955c18d141d242e3518fc512161e7292fc0e925551d4e2548752824f0b4409343758e6e0dd426d4f5980e23d627f4c6531fd1454e4968ad692171b6c48550d98c3a25fa05ac69b016a454a283c50721b10f0e0ca85032546497a1dfc3c3077d3d1e39c8f469f9323fc7e48908a51f4a3c4aa52c592aa3e8c4b049b193621ecc52f44a392fe25544b686d9255d065e25084a2830f061c0cb8664a3bf03c44b047bb8592080c3dd4ab78dc20f9c4b58b210402005c2338ab71616028c8ef498993120e0447a52b99e1a2a4c11c49418e12090a251c4a312814ad66788d1903c2352a7e9c3e712d638e43d6842d1fa5252e36d894aa5330f443298b16a01b1cfc806529189523f22941ca4709be27fa529c58f14a5498e32f902ca1eb038c87a51ef885a10ac3984e3f8dbe38fa48fc91f13e9199e1f080688ccb199c33280689fcb1e743d58f24986b1ce41778e7c895b1acc325865f095a474226bc7390d66192c32f91d123fe1cb421882f10a5d12b626b8e54818b12b40624a3b8e6e47fc293865f186a0bdc1328a3a8e3f0f9c27d90ad09ca1a6c38f896a965347bc5da407f965201fa593c64703b62c9c2d94b518e722d447f292629187230c24c88b6a0e30f9c11344d789ae41c2932c73900c601941789264a4c7018c03282f124c529c61ab8e4494cf29c43208a6688a311444cf527f801a0162929cb9913a12fee31d86350cce38ca5e0cbc117f607624e1c6dd0db2270a762ce071d8a1cb28a7c2f7229d48de34787190c6926ce16b89b2944314ac5104211827a084400b522f878e11fa8fbc5770415171e2bc85c6a26b10e471c503f869a10f47394ded949210124dcc4a1121923ce4dc864511e52dde5b18b771bd939ee290862d24b644d495a4a4d8c9240fa4daca4d1cf523e647c864513cd263e4da82df131d2dde0f780ed16ed395e72b909311c147c628586532461248635d88531d1e24828decad32141268e4d18068a1430af417f9093857a059c72b4f8b8abe15541f784e0921b191448643bf877e15d26e7c7090e0e103c20688ad1b8f02143a44dc3a14210321afc35f0c920f9422791b4945b019c84949fb93f6297a515ca33145628b26dec6e31f1527962ca821184223df24dac9b505ae27923d6c05f00c219d21d5c7130f5a21da1cec39d0756373c6e1839f1b790e766e3839d1b7e0e846dd4dcf874a0e6c6e7438786820e1c71c498b85be262a105c64913ba082c31a5089889e192471d485f8dc2217a806c6e32505169635285a49f6329dc6d04f7d87ca277251dc58f1c3517ee2fd850d14753d06324826694831bcc3788a41081d3c161f288bc9dc3313c6b6829d1a413ade0098378998f2824780832888af013c22b4aa39cca2a8a639c64915e52cd638a8e35162d2c9e8698b7d20592c6639e923695e7141420649cf89fe394a4e5c9cb0b7e17046c549cb9a3a16f469442678ede18da105c2670415) (ReplayFast.packedGroup 6 0x2dc10880b1027e04146f883c2816f02dc72f428193ca065401682cf0b36190418a828108a21c7432183508c8306546f84281850227942cd8649032a00b4167831507ce25ac8d88451050a198450c80dd03e511461f38649009e3de474084511f790a060ca859b0d76214c411828113724302140c1950d76214c324802d059e0c541f3896b1c7210b4739834d050100d616785970b2a1d9c65a8641006a3f42320c5970b2a1a7432485091bee1d9c319840c8bdf0f9c487454f8d72214c3f892c4894b19242b485b507c246d41a68fc88633191435c88530fe20b3c29286490a4e194c33085ef03e60b5418c886b107a10b425289590a9e46d22f7c6490ad216d41f091b5069a4a3a293c6491c3618d482e86668a4b14241f3896b201e264c92643518c920f9c4b5851b0cc238e218ac6b910a620243f8802d0a120c541a890471da2129218ac929062a24c228dc50907ce0404272435191b6239c46b835111b10f0e92889ab136a36e218ac92506a2249a140d2510bde237c4958951208d09f60e58aef160e2e345c28543110506560168509032a09f429280570ca20a04311913d0c8215540b48701062a146c1e14525805a166c29281850cae148429383c31b6a3c32292c73f0a120b3c324885f1c261a0c92d86410a4a149c373805f009e114c74d8d3f14e200d41f28db506f11b9e732866519b1195e0ca873f059e22e4765925708962a8a320c8b91d96112c604427d805a065439f85090c82015c328913d0cae1b9c0b487011e520c54801827d06ad1c060ca850900ae44f40b4865123021374785910104ca29c2373c19516e6037c7d746578a12015c328873f1c22065489e92a316e6385c28d865702d2190c08b91812201195e39f82cf16163ebc54e928c8c8300b432084971d0e113c3df46418c8225fc76e89548c831ae442988090fe200b40ca873f0a120b3c35b859b0c92217c3208e130a161b9c38082d50cad1c0634582cf15a244047fd8ff30a6d1b9e39f86491c220b3c284885f0c8644046da8fb51fe62ad430a8701251a2e3a32bcfa9113e256481189648c8705bc180826504da386a320c02d0e7e192470988b91616113c3d989448c47188c13e87948c4f00548294623832a3ebc880845923f620fa28bc517196918660d5914c8a9f0d3459744c5913213d44aa4455906247c45ba430b97b2170c5f5402d805a1adc2cd8b6e805b00b435d885d10a61fc430c80770d4a188c44c854f06162954734896086171f0c324859b0c8a24e447182c904061154185896c88ab191447182c90c92140439b84c5149a31bc3d9868705e6251490484548a9f216c40b86491cf60f9c8e88627127225b44bd84f302ee12842f7903f0a9d189e32288a311c5188e016807711321aec42987b5127224bc5bb91df16c50bd632482c904061f8402a80511efa44b4503909305ea19941f086388c3300b403b86230c3101f616482031d221f847be8055225a281c516807c8c47261c35d885d0f8621446fa859b0c4624e441d907b04e2194c748884d1f36481a311c6bb10a237d442986d71272238c809907b1d1e142c329923114a9186601680770d76214c3da86190c4624bc5b191df1131186603b893d124646ac30c8ed101da28a2311cb77125d0c2e0bb830b061a0a4c93e4619911624f22bdc2032141145e1048a0686233a3c36d8964852b082472b402d8bfa00b20cec6e70dd62482016c02d0ca2145c28286ad1caa190a016c2950a2e067432086d9005a0c442bd90db069a18648758bb88c330bb41638739165a4a34522457b833a190414a85170af6141432086d917721aec86d90eb10a60d3423088391f9a2b241e8916c8af71b642bd92692592236a2bdc88903e221fa188c96f24d2226a14ac5170a0a1ab40ce86410db200b414a8651059a3954806865717710a5628b857b0d5a067430b90db069a186414a882b1e86499453c88e1062118660ce85170af6185c86d8641069a1b645dc8a5508c2148459690ab1d96495c5a8457b8a2e067401686410db2436c5dc834d246e195a28bc19d0db219042bd8517033a190436c802d0c32256441586228c33067430c84f5245118664478f2b1b6a223228bc19d0a2e190436c857b91262ee228bc5170e7e14040ce857b0c82185c7e986b91e1e214c29088391d96495c9328a8f07a20f7c3138e651dbd145e0ce802d0af61b644ac8931051a3e820cec02d033a145c35686510a0a39544c3451b8dc219442808e530d161a1c2774517833a0b344bf86430e72145c1768c6e8a2f190c39c861911260b3428b851b069a20bc8f18bb8905f1ce4166865107ce491474086830d0e014431d81fd1d61145e352895512da24bc25386bb10a6216c3f88517102e258492286891cde34ea321c02d130d186637086510a02394c345868709de00b44c38e7b23c61864311c643177118663528955125e258435d88531fa6145a0cec619033a1414356802d12fe19244c387391e62494435d88531046188c87589b08c47141423083e7173a462c1a6801123ee168a30cc19d12fe238c01686ad0a0a192451c89870c8a39ec8f18a64833b238c0ce88930c8a188a0cecc73005a25fc0ce861911cd067639f82c70a02217c341868b0c920bb441792030e4e448439681691fb218c41ab819d14e210147ea83288c33191430c86238382)) (q (ReplayFast.packedGroup 6 0x44d431a404b8bfa012a175c3e5225d0ba61f28016833b015c16886490a1240a48fa923916e605040fe8201148e025c76d8f4b081d065e18083b8809700b4284800902321adc2cd82a5032e08541688057033a11b405c914702862dfc30a8c5517c6308c714808f1176012a0cecdf1005a065c35b859b0632002435b802d032e0a946cd80df01ca2dca0cbc02d033a37c48a38196833b166c0e580090d6e0a9403b8649005a1a9435c885324a20ba48a3861516c233f4441879d09d6258423083e707122c2c4cd8ba103390ba6004925100ee192401682e907ce0c448e883b905d6100a188c0090d6e49442cd81cb054a183c5b08cfd11063cec5dc42e9a4a226d418a8945070e002403b8649136a002403b858f0d6e0a941888db90d66197c8b88b5921a60ba21c3c59b00121adc152860f16c249446dc419d90a237d400486b70e8201dc0ce802d0c92290c35686b5070e11841f38af7215a483c082813c880736e452586dd12610676004859b03390bae004802d00ee0ee437586e905d611544c592af131d0ee616585ef0d3614920cec8f9033a43dc48643118d72214c525831112150e26356864908c23af41f38af7215a2c2c082813d12d61c8c907438790a600244d8838707123c9c4bd438990ba1f0c42987b5071213ac4938b3712650e2642e87c310a61ed449a8b3712510e1e46c84eb11b50c5635c88530fe226d418a86451212493c47f43158d72214c78e894b15ad039e07380e116e50c0632485090dc20b2c18090b30bdd0c06083871e85d317ac1dc85e2801317f400442818d2245820dcc64900ce0f8401e81b8841f040c40641958a52399a0c2c2cf1fa244f40588a9c807b19241f0842d236900d68488116801300b401a9187005a0634004873f006a00b43568bf909b5002601682cf006a00f41748009030a145c2318363147902f61c48386807b02f472f4009850200d40168509059e1adc2cd803d0c92279435d885310120c047e8813f009e03b4107858f032a0da41fa85df0c7619848848e0502d2146c0048691245900262c786490bbe194c356920f0012468c4fd4195807a00b41678509060200d42cd8195090e01944f286b7228e2514456838d0c2a497a107c02d059e1424180813f1cbe3f4414080350d5a00f435d885310121ed441186490d6e1ad4107834d07ea0c549078e3900ca339218ac0ed0b3615dc09e85a3020a23cc41a89fa841f00b41678509060200d401e89e50b3606542018486807b00d40168281059e1adc2cd86bb10a6208c01e830112fe3a5c1a691470d5a28f40ca86910d2e1a6c34f8065155a298c4af403d85021aec4298823006a00b428482cf007a06f41808e5f062a0d340ca8ec100c6121410781dd1ef5100e35b9147128a18341c888ad24bd0c562cd8a51172617a2180c035017200b20cac509032a04fa174c035005a142416780b90a0e02dc09f8953009e0ba41808185020604f418a4301805a0b3c28480350172254c09f850705020c0413e8ce51392121424b834d07ea46c420142e9850200b41678509006a02e409f8ac5016e11440c2810305d204f47a04451850200b41678509006a02e409f8ac512a6141c180827d19ca27241368485092e0d341fa8639080743944bf4281805a063401680350d5a1ce45fc82cf05020ca47da827d1e8d0a0601680350e721ab45fc8f4705e209f628482cf0172141c09f8403032b33947e64035805a14241678195006a1ce413e865124b2033434583d5050206342848651059e1ce406692590d160f547088e1700ae2dcc89e80970946114419444a3953a25ac3948b0a87ab1ce416782ed0b321c9c8908ecd0e590a0616785090e72194406683d5062e0a021eacf0b0c3248e213ec02d031a00b40ca803507aa0bbc17882ed094a0b3c39c832d0a121b7c251870b019a02dc6f8854f1fa2013c73291e10b3601840748b8f04fa00fc1e391b28a9f037419645278a5219a479744a3832a18fc32484a2894b00d41ea808305de0a121eac0350e72065401682cf06520f5402784a5050a30d46f88527038238044bf4527805a0a4447888d0894b1ce43248e111b650f5601682cf006a1ce40ca80b7065214247e8913d01620f5414884510c7e128a228c0cd0e5e1cb40b4826115b2045c26e840a87ab1ce4324885f027a03343458ab50e5e1cb47da83d508160f9c3189203022d00d6016818d00690f0e3138e94806b00b401a819505031adc2cd8df116e60a0418cd11f0c290c3e785923903562aca140c0dd01be366a01ac035032a0a02175c96f255e2562140c59b14a2128a108c0851d3503363469050807b3e7c4bf4035805a0634108859b03961924370802d0a121adc01e86870b1e00d418782e9122d00f601682cf032a084429280cd063226e42d58281007a0c52140c59b18ca4302066c2cf0a120bac07f8281019a14b45014319805a0b3c0ca82110a4a0c6418a804f1fa202a42a743519fba0f0c70d4319832a00b416782110a4a1adc35c88530fe202dc2cd81cb0c1e114429390a706a20c642528c7086a300b410882cf016e0d44228c64900be013c3d68267160a3f741e1c209002d0d462cd86b70c1e065401682110a4e429c1a88ff30ad10d462cd81cb01d2342469b81e11ac90c56330852685033ed417581f2842300b40c68195005a142416782810b2e) (ReplayFast.packedGroup 6 0x19c7ad8f0a8a8b162c7cb8365016215122c5c58b031e015c28482d101ae050c284855f00ae193c81490ed1d3e1d9c0828a1a8b1743341b2858b0a66030a2a2c55f0ece40a201ac0351df615122afc8d10abe16bc2998f9691a3157c168864f031a2dcc8898097016e2bd42db88c386d625722afc18d0abd039e328908101ce4aca45dd2bb205922ce36b90de915b1aac2db86f10d4122a6280856a8ccf199c62d47039b2a38a46c78f5917c5021e73d85210ca2140439b86890e061a0c2718b950e5e059c13681ad06ae01448128e25010e08fa451d033008911563528454913f1e2477a809301f2226e261852c912704745f1488f99fe356410e8be4839349d40e4488d92ee2392445c00f0dbe1b94786803f00c202147598a40909b0b3c35586df109921fe39d8ef690d71ac488c484d8e720f6a41fc20503f607fc39083572565198e2c48e9d0592080c56e8b811e0a281c896886b09de198a2c6c6b10b191eee32785890f762ed214fc29f12c63a3241ecea11077161c30286b122163abc033826b071a418a406c20518dd1ece4c089a48f2b12242488c68890726cc4f144658aee279a19ec4630d221a6c58186052216119434f86970d5a1b2c24186f9067a438a3bfc08115211d9e0e381c5002d1d5645988c2858b44b416247279a5a122c62246078df2181a391c8d3126d090612082430e3b096c50547018dfa1be41418f5d200a0902374c60522d11b9e00480768caf128485145078a42195a171c30107ce2414283420f838a1934282820f21aa0b8a35ac67d137a2ea2353c8bd200238ca017c36b176a1624834864d1c7222f458b8061089200f4203802f1f7515f60f08a931a9d15ee16486e50d56228c2c491f904063a747be8a07225a09b458d919f0af637cc2be469d8d5617a22e4c5f30af21722345c85310a220246fa89ce8773174471a41b987ce2a141dc8905037111061cc84408cd312fc78643ed87da1d522eac5d51a0d199e62c8c5c8c87019c7ed4641a1a63fbc11c463b98c63d9a2fec00b1d6d17ee12f921c8907120c24386910df61b2a2f7cdef090517a63268dfc8bc743cc8538e8a8bbf22fc71a872a8b8b022c74d44eb8c8e13aa2d5c3cd245d168e37d8e608b3319b429685fb1f61163630286cc8aef09d44884573948e3c2a27ac4f51d0915a600980571df646b22afd0cd174a157a2b1cbc1178a0e6c45441a78a5a19b453b85fb1b9630ec6478d491a7a008404881a71bcd157e4fc8017038e2c02292c69b184a37ba291cf0d080d136e28a84da8a3f1aa492e45078c9a16245da83e717f513ae2c48266898f131c2c68e7889b7434483b85c4898f433486a8fb6894b4a2c4f844a38a12193455f43db8a120f6a22bc6a712a91156353894e88a33cec4b644038126240a1f2c27511c50e260e088e2870f0f9448240b7859e063405b4379a4f6431a0dcce810372115c73942b38df60aca1bac5051bda2bca1b6c9bf1a090c463248b0b07ce0c42105c3e71ce63a04105800d14910d8e08d877e86bf417c4bf431983fe457a18ac6990d161eda187c765080d0bfe02a836d242d083e2828f7d06c60f94114840c835b4584034419d8596192487785170c920d8c1f291b4809700ac1bc4031801201dc324802d0a121b8435b859b009600c424b820f05a2015c0ce81ad089e18542fe91a50ab22dcc0a09275012e04f48ed830e835b06744ff83e70c920bfc02b82d10a12063c4ec8861039a05047cd81ad02d2045c42b8ad4841f00c424b804b005a083c18a844f08a602e48cc8c04862b00c4107804b005a125c05c914716620dd44ec8c05098e466217fc50900a64112107c04b041e113c3df8030841f012c016800900ee00c4107835f0f7d083e016800900ee012c018849713b2063c93786fd016e1cdc28486b70b36072c1078b6f005a125c4ec850b0d7621446fa8314841f083c28b912d15a2005c17f82691a690c56004849d12b20b6c74640e78a12014c8214031801201dc324802d00620b4402580e716ae3cd40ce86b70b36063c05b82a5039a0c5418c8f9b089e15cc6cd86530a163f1c53440e7805a00c402b82d10096002403b86490dc21adc2cd818f225612ec0738319080617f45af855e862b1adc2cd86150bfa366a018c009005a1adc2cd8031062a451c1c34315801200c402586b70b360c5422783878c2a17f450b4315809600b400480770c920c541f2835f1e1a391218ac02d001201dc0258031031e49bc39b856d0dfa02dc18a82830a121adc2cd82a5039617f46cd8cf90d72183c429858f0fe20e1c1078450870f063c17c899d1ade274405482db1f4623da018c04b005a063c00482830a72046435b859b097618542fe80310aaa0a940e58cb91aae367c67e8073029e05f43c4875b003a3c345f14031805a002403b8649009612ec2cd89450d6e18542fe83870962063c14182a503962d84530925108aa128c16589e514762b5c01883888947063c786840288ab002414181db18e1080610091f488a3145c42b8350880719242848e45081e2a941f2899e8713002417c8cb91ae6355c16d830513b500c6598803108960f9c32486e10712158c2aa82cb1616146c348869b06ae219c906403187ce192401843898abe03a45af4387a36a1c5492f43158c920f9c28f85231c8a013c034920d0d3604f408290ac8623))) (q (q (ReplayFast.packedGroup 6 0x11043f487e715fa401c3ad8865032e272c26191c88403020464d80831a26060c0428d2100d6092c4f741cf878a069e0c18944832f01ac02e8fb9008a40440cb404983060eec4a24033810a348469280330a86073a019cd250066347403c8bd3039e021469081831f06069c0428d21082e020c689824b048e346468782010fce401c3ad80491a3e0cdc13d83d7092231e42618c4305720592024c06b00be18c400e8ce103562b4c8f3821505720bec02441a79a520aec0428d21030609347c181ce8067081469280851a42105c01987630fb608a2019cd25034e09bc68f8341010602046898c9b049a091c6948d0f0c62396400e8fb909f633846089155035600ca17dc11d18f109be0428d21082e08a43f390070eb609bc15dc0831a2509be0428d210496091c68c8d0f00f22f4c1378de11a3509be7f08a9f0986132c08c924118f108a60c180851a4201ac21f420580f22f4a100c183010a471c69041a7834e073e0408c9a834f02146908d25082e1f540c180851a4201ac7c04183810a348403083970306348c1d2839f1a363d5468e41979822064c68f4183810a34840308183032e349c1d381a6832f060c1cb83b9032e34a20d3c3af1a35065e0428d21083201ac072808300f2035464d8d1317a6310c0cb824d02963b9a0c1c397010a34840358d1d010601e4040841507320e846898bd31936346c69381970eb6060c694824d039d060e0418d13010a348420a8081193601e45e981970eb2475c68c87c50eb6060c69281a71a3e0cdc1ec8617177d069e0418d130102326c8eb8d1900d62c4c58a81a71a1e091c0e7cee30296071e06a8c428307020464d814f0305069e3188ec7068e172c33b41979f72037c608418380f22f4c0408c9b0106344c0428d21082a01ac0cb8d1f0676037c06a8c11188604840c187590ebe475c3c684911a3205ec7ef8d248307060c02185af19c1065e0428d21082a0cdc03c8bd3010a34840408c9b0106344c035819719c200743ac87630f8a475c3ed83d91a32185c5df8d250a8638f20cbc5af0c2a12dc41941938232047463c80971f81060e23e8fb9182105fe2d9831282e31cd435790b913521cb20a3c6ab07b5049e7548abc820b041423490ac81cf065c14840b1a472432c78540a78d621b2a052c6951d3a193c05285b106d63c3437a803f2336017c440823e814b1bcc32780a7016216bc11480a481631bd434c86950d1a1a5c32788c31159029e34a86f5014e2e2c549832a814f1bcc32785af014a14cc07380351dfa1bd40538f0d01c641a478f8325024d029e07380b119ba194c37186e10de616bc32784051cb2014401a8efd0d2a1bd434686df0dca1a5c2f5817f014e038c7868a8d0b56182c51582f914ee3bc43ee84a716b5029e379864f080a194c02880351dfa3e9c34c869704de01a41ee8767019e035c05340e780a200d477e80b10dea1b7c370864f0a66039c1948f0d20d2182c093807714ed049e36f86e10dca3c34834860b00ee19b44cc8b7081cf1b8c37086f30b5e101472c8efd024e073c17d8b9101ce2d0c5a38ae515622d0458785c300ea3ad2073c1cf0dc61b8437985af080a39642f686950d1a1b5436f86970bd6039c0bf8f110c3a3c342d5860b118e22c45158a7712ce1f72093c26d2161039e37186e10de616bc2028e590d2a1a3436f86970ca617ac0bf8f0d151a16ac1cb860b118e28ac82a8a770fba129c5c340b18c9e1bcc2d786e30dc20194058801307d214cc20240b1828e193c37985af038a17b434a8e9d006a1bd437186df0dc21d9c0588efd01ce14cc093832902de222c2b8839720d2182c1b08f1f14ee22c48d48a2b02fe1aec3ee885b1816205c4ad854920aa2d2a093cefd01ce0cbc7d386e30dbe1b8409381710b5e166c78680cb19ba0e5c834860b00ee069a0b8cfa703061b9436f82f902e1060e37186df0a59049e02e8a8d24dd039e07381890dc61b7c37080e300ee222c834860b0b31039e0b0874e816316bc379864f014b14cc20740358d560b4402b855f006a2dcc8898097030602947a887b7024e128c54e840900c6019452082130ae5029601a8b7305a2444c04b80a523ea071c0e28767256614cc86640a5814a1bbc01a8b7305a2444c04b818300ae1aac058876706ca3bec4828f4f057641ac6fc40b1806a2dcc1689113012e060c2af923901ce1c8457a80c306ca005c0ff80b081cf48e412d82d1006a444c5b98097014a1bbc0c1855f0d56041c9418a8a814b00d45b982d12226025c34780a524722c0454980c281633d7408b40a5814a00d45b982d12226025c0c180570ece0d9477d8905016241ac08b40b1806a2dcc1689113012e1d9c86686bf00ae3bec0e280a50d1e3a7434986910abe1aac0fd80ff107e039c3a08e3f0c2502963478e9d0d2600d45b982d12226025c2af805723ea3c2c0e287671eba4acc77d8a470bf6045a01ac035014a02c40c1c1830b123a743b38201002d060e1b28386814b00d4102856905a2142402b814302ba00d40c986e10b123a74355885f040a157c0c18741156e28446fc80a50d421c649158f1507c2062a0c9c0350a121aac168885f0dc2157c02b864f1e6a15640c98f1303fa2b8a0c1c0350abe47648e79028806b157c02b850905a2193c0c1858b106e3e5c76d83650a8a050c81481c50ece040c0828035210a) (ReplayFast.packedGroup 6 0xc6088471004205a40198069013a310c04788690ee21ddc3cb87cd091a34748dd8359000e05948ee81291936151c92a41658c2e0914153820703f2343a04ec04117a604b4692903d0252326c09784dd02ca027421883f51a3605a40198069023e3484691802507f2073c72482070a2e26544d041cf874a000c608847100420cbc1a083591a3a064e3e4817d8fd20aa2096c11f1a4201045e98d230a7e04b40c981291936053c03a817d0f1e1f6c13d8840832704b40208bd30273348c0018c1107ea346c6028471116904b60208bd3023e3484691853f082e000c608811907ea346c0108471074a04b421f87e90f92200c0c9412d823e348469180751936033c2458c42823f0aec020cd2300063044020801b023e326c0368121025a025c692813918f20fac68d8471039e310c89185390541073e26e82008273047c64d812d1a4a000c6088121012e348c098816d03061dd409c41838f16060a08fc1cf068238740e78197085e010469180031822025c08f8c79019e310c38a848b1a4a46ec26e90891c850bee3a38d2484df033c62141cf9a3a348c06781ce825b000c6088d230242025c244812c812f000c608826f011e310c04880968557033c64d427b873e0e2c68e426f9a42000c6088071003601143ae80ad8eea02b2100d0671d3205920d3c3d107d60fc40d38d1b17a61d7c3c6826f18f22e5c100426f8006304424b843d01223ccc5848902840308040b484dd23c9080668e81c781ee349209cc0031822046c0488d2310d204e20d3c00318220fc47dc8bd2830700cc3a48427000630443be83d30306344c802825f197d060e0018c11012205243be80f9098600cc3a481831a5201cc07d817d1a3209940d38d23038e34741a083b51cb238842c78a7c838f052421189ea834f14e421385410a5e34920c1c26104da344c07d8d1882730fac68d413182e6000c24b80ea825b2e5c68e40fb80e640aa07bc4890922071c69140998066470c04c80e50132326c1dd8715038e348468f841300ea14e40018c11029623f45e9913702322e7c221878e8133000c6088d1b004234846918471074a0264621808f01f6326c2b6814b086a221408d8c7902d214042ba873701ed03ee0c780fb0132310c6918715091634942a9826e81f7346c6918003182211c41de8d270da618045184099819e346c6908d23074a000c6088471004215b421a816d0132140c2ba86fd0e6e04fc07bc537098613747b98d1e813315b464d8d1b1a42348c1d28003182211c404c88af077a349c3698601116d02660018c11023631e4280903d04dd025e5bf8c788007000c04c809701be03dc00980110402347468d8d2316262c5406b8c9b01f634842b68075025a0ef469385db119a34a42dd9219109633843f480230b3e1f2440e835d093a180a096c2011a3a025c06f80d70ada10d448340fb8006004c1008e1d1a39026604d80990026080468e80f71a36037c6918b13162a0e5c1d283a901f5000e1008d1d01ee037c001809716262c5406b8c9b004e02fc27f847f148a1a4434f846310fe3b3c87f856d0bae1be439b8435119a1ec45318ed300c605bc1de8a0b1a32349c9098d1281f7348469384290b99000e07b8d1b027234840c18bd30262326c0968c790292025c29c811900ea05f43c787db0f123bd43c3850301be348c2ba856d22f20e941548737087e347420c8d2911963cf468c8d0f00060aac30b80fb0986396209cc18317a604e404b80df1a46032c6218b13162a1004298848b1a49065e01991c280930fd4024843e8307060c13d8097032e346c06f8d2302e615b40d383b3114d09ee0cb82299a3600cc1e09198832f065c0368182832f065c04b801f023214e4022875f0f1a2e7c0c78c9a812f032c06f8d231886025c13d848d076e3472102c3b31a39025e04b8d1b01ef037c691827b0766069a04bc0df1a46025c692848b032d025e0c18097224a310a04bcd2101be348c2a3807504f60e5c07b822918f2025c0b49015040a0442114c0f705f6348406f8d230a8e3ccc5e980ed00ea3e9413d8229091a347421a83bd06262e64423824e8627349c1a68d1905ae0c146898efd22f629ec67091570582167c4d642fb9a4209ec06f8d230a8e01d41cb84470f1d03de0a58d2101be348c1148119046e1e2477a875b091a2a7c68e8bd3086a04b463c8093113e03dc8a08847098614bc0b78d191fae0b5c4e642bb87e22f4a114c22904f700cc902422981be348c11483bd034f069c68e422981be08a413d8369079d09ee06f827b1c6e1b441b486fb103d09ee26380b91a4e037c1148369148a17dc282826f1cb23f2c296895b1a4909be20383231e31091e2a3853f19363974692422981be080468e83ad16262c5470186910d3e3b3a100c0cb01be348c0e7c48d1885064e1ae802d0955060e06b8c9a823b1f8c3c7817c8093104c68f40338092348c0198183010a3484035805d00f202045e98c9b0a8e073c68d82010232048408e8c1118f2064c47082059a3e130c2098e0b1fc1080603c8bd3010a34840e78d1b0092348c0408c9b0a8e060c0358a9f088e1d8a0e7c1cf1bc234720e7c0851a42020464d807917a6012469182a90fce1d6c7dc8c11034f12340cbc0cb1885012601980851a4201ac0248d1d082a01e45e980811936073c68d801f040234640d383cd1a4e)) (q (ReplayFast.packedGroup 6 0xef46938601095614e41234041800e016c29140338066010202dc033193603940198c9b04de348c02483b70066326c24582fa809300cc64d80cf1a3a00cc64d8c43091a03946914033809200cc04e4049809200cc690854300ea001c68f841d000630441cb80971a3a016c68d8021066610fc3f483bb0f9240dc691405b812e0812019c0490066016c04b8c031a39025e07b804880b70edc1e480f88093349402d80071a3e012420d8d1d082634841db809702da452c4394097800605cc075404980b6349404b8049023e3482024c229009234a402d8d23012e0e5c1cd83a91a3a0ee46934097809234a40968d1900b634940b98003006604e404b8251025e402a09ccd2500b605cc001807500e6348468985b5025f05b407540979a4a01246948439025a34640a6805b1a46000c60880331d723b8c3ec87c90eb61e1c04b8bd3004a04bc08d8c7902d201a41308d13060a060429c8547007e34843b283c11a3a40ec68d412f829a1f643c38eb90f9221b407d82370a72344c6908ed9078204e468d4097829a000c6088121012e2abc07d817b042a344c18189c0809304bc68d804917a63a7c04b4049825e346c02d8d250092047c0a84049825e346c0968d1904b2016c691804902a30ff4690404980ea151c8a887db009104be0968d19029a09640018c11025e05445e9806d203a3b8a0a8c3971e1904be02d8d23025a34640018c1108e20d34097807500da01cc6908bd31a262a042008d2702721f1c3e7916f1a3a0edc31083ff19c216e424389d48273001c68f833300063044238802106b104be0038d1f029a09641998003182211c40108eb90f920d62096cd25006604b44ca8d28825b04bc692816f006604b42158e2300b6265c0038d1f1a1e189468d8d13027214cc6708b890f42057c3e841399a1e094c0038d1f0c4a348c68d8d27075204e468e83b7128904e68b785bd0fad04be74f812d812e2f4c02d8d231a42151c03a8d250006304408f812d1a3a04bc68d8193207504be02d8d231a4200cc692809717a62654694811f00ea151c0968d1d000e347c19b812f1a4e0f1c04e412f97062bf40be412d80662654694816f000e347c21a812d00d2388c122825f1a1e344c22287eb23121f4c68d865b06720ecc48e411f9a460e5c1d2839f1a36229c68e405b9a4a016c08f809d812e0272096c0070066232c0b78e231e0d047e692805b00660e1204bc0031822048404b409d9e1a2f4a02dc3c509760f2402d83cd1a36001c68f8d2100ea0e5c68e8d27013a31e40b484410fd21f9c57e900710ca3f844e584c31acd02760038d1f1a4201d40018c1100420cdc20d80330122046c04b8bd3023e1794425809d1a2634a46708261132a19742cf8d190f8e0d6c53f87430c2e343c0d082250419047e08d8091004202b43f4409d800e347c01985e51096344c69482611e99016e1dd805a813349e4296405b886a0e34019800300b640240038407159a026433484c080b710d42aa8f9c800f016c5e9809d1936000c6088121012e069c003405b80b634748df800680b7027464d83f11a42016c68d812d18f205240978139038e047c019824500d205bc68c825904a2092c6948d130c62089493f820c8273000c04e8c9b025a31e40a481c7023e0fc469083f700b6346c0198f97027e0b2c097824500d205bc68c825904a234a4098c6311c0d04be1cc84151ff104b60e383f907ee001c5898b15025a04bc3858557054104b608f8033038e05a403484dd202a4774005805902120bcc29b411f8862001c0e391bf1a39028e26183e8813b0394003405b800e000c60883f517a60fac04b81210083039464d400780822f4c051809d0232001c63c805b1a4a05540018c11012201045e98d230916310c1f88d21110a0aaa04ec11f00822f4c02d8d25000e31e4691800318220fc41fa8c051a42346c1d2853f08e20274255848b0d6e02646218755019e046c64d409d8006304404888010ee621a4245811b0139047e02d8d2501f3348c2448d1c80b701045e983f51a360fc46908d230006304402d8d1d20761f243f4848d055202761558c4280b701045e9805b00aa015c0018c111a460fd468d847100420fc469083a5180a0fe40038c7901220d0404e8ce101f221a44578777077a1f34693859f06b903e668d8d231a420e940018c110236326c0b180cf1886054407c83bd16f23dac68990551a5103e60018c110236326c6708d231a3611c460280331a4e16e454a859f0c02289a04ec04117a6016c02b80031822348c1fa8c0507ee001c63c803316262c5411a8845013a046c64d81630aba2a54127409d80822f4c02d80570271016e0018c111a4601045e983f51a3611c401083f11a420e940038c79012200cc0128059023221a43bb87cd06ba166c0e5800300822f4c1fa8c051a3600cc608800718f202441f88d21004a016408c811f19360fe45898b15026e15742288d2310d200841d284710eee1f341ac833506ba1dc402d850b07a22c4467085a11c1a027407c411f80063044691800718f20244434877502922214690818302da04c2051c3f51a3502760a8826e800f01045e98033025a349421884dd02d201a40038119202a044c008800b0026028c02c8e4915aa0fe40fd82c9132a097c78a9276800f047c6908d2300822f4c0968d25086213741fa8d1b074a) (q (ReplayFast.packedGroup 6 0x2a145968497125e24b4940897f0c021ae40f883d12562214c4b687b51072148431582ad0b0225ea07bc0f712da12c408f88d514aa11848b3802d805a25d208fc497023e29547e285ed169203e208fc497168a0c6a07bc89909e6128446a40ef86ee00d447186010d76214c3da897f05222eb449740c5806213144aa88990d6e0c0c04e817302ee25b446387bf128a116c57f86bd069a0d4c42989750fe22024744811b018a01dc8ff91ea818b142c29084d112c100c604e850501ee25b40188173096243fc4fe88c7169a11642b7859308a621cc1ab894506362584285845f15f60e044bd92710b220754837403181ee25b401880c514aa49242908601092e4aa472d40318d2200c495f8974818b03dc4b680ef018a0c6a077c0f712da226404e86df0d7a3dc4429885d10121f0c18482d504961cbc285852112c21b6c22f90f91b72134457d841b066e18fc07880ef134e24bc16488e301fa09dc76b40f7913213cc0bb83031cda48ec4b0850b08c22c2c03b409d81ee1cdc6f890c312aa04a44b0845d0db6047c39b8df108a225b437c86a30fe22024947809d069a238c3ce8e8f024e25d44e285ed0d72216c40b92bc8253047c39b8df10e7224e403b86bd06023b54429902f125d049e4bf8f5f006a03f208fc7371be21ce44b68939113205dc03b8031211a25d47b8892f0af60f9207bc73900ee00c44ba89390e6e25b41b880f711322a140bb8e6d12c103de39c8077006225d42c48e790bda1cdc4b684a101ed041e4c28c8d01f300c44ba40f78e721be435c885b102e214c4048077006225d41b882e312c2143422f90d681672ffc4c280b3001225d2059cbff130a128435185050d5a496447187390dbe193442687a9250e02cc79888990d7224bc429880922fa3f8c4bf907112c103460e980028163161c36f864724c638248b18e05227638cc12a9132813b117414c40978a0241fa04ac27505be3e4202dc3b11d45014e4ba805316de0e2449c83e50d7621643c981ec80a70a0c48f81cb111a0a94673404da21e296a019c03300a6142402684c3081a016c29584dd02760a0c03b891f054a025404b405b8a12103c02680330506014c261805b09c6050434886fd0e5e1cac2268077054a247c04bcd4d17ba3294623840318fd016e40a8509081a0f8c207803300a601343718119020e040426f8069048a016c02788671b861bdc5048e9500ee0a0c48f82a519ce22341e58b0080b70a0c359839500ee0a94063891f1a9a2f746238ca51aaa353c036801f02961084777403380a6142402682d1006a015c482851f22263a041f1810109ba46340349275039a06ac0d48f0b04c2097c39986b3072a183c2fb8077054a349c0198a6c80a71424026817300a61a24348846100ea114404b80b12072016c16889052052136426f8a350c520272058c5090d121b8c39a81370316103426c8b3c812f1b8c740813702521c7a03ac04f15c5016e02680e700b5014e0b9804d0dc61424510809700a61abc3598acf00ee29b403a80b1019a04cc0958b2d2156016a058c6af02e61cdc38d805b09c627a424240758d5e0a943598683006a1edc48290290c1e17dc38c90c91fda47f2029c0970a1228840348173009a1b8c02780530dee1bf439a8a3d08a240e403a803500ae2414814886107862cac0a184dd013b01dc01a89c314ce1bb43e189f5067e0c3416a827101621cca04bce81025242b203ac0e7009a28f40b9805ba072114402d80751386247c37687c3061a24ea03ac4510c02093c8a9405ba2361294300824f0d7221743e183e50619014e0268a210a1201a40278053059604cc168813510ce2cb4740840d081e142c3a3805b05aa01dc03a891f0796244a03ac077087a11440b9807506421154528892d0a9a38644f0407588a240e44e1911b0a9a38644f1405b887a0f44228828302e61cb4135807700b640e415289c3123e446c2a684831a95016e396865308a205cc19084bf08aa1b3c068805b08ca38544bf405b94a2072c141805b110624b42a6405b99be33a414e8c4080a71b8c03481471b7a1aa40298e7d0c1e17dc8d240538d521a1c711825f16420a947858b3b00ee247a027c521172a09b472d404d831a1ce4027850900b601347098195059e014c19482111cc9014e28482cf0e7203342e28739050a39941fd404f909a1ce437f86510c92141c03a905b0d221a6c34f8ec50396013c7da8ff3013a1a4418b825d1fea3ff404b8126809f1944426864900ea1ce437f850720b6072c3488ec508d20b3c027818d065a0374663404f8d221ce4027805308ce3dec07b872f0e5a283c295852904d62b0207bc7391cca149c8794097812e488a04ecf7b016e486a04bcf4509be101a03ac07500be1424510819516f601d41678191009e3f4439c854e80eb14240ca82cf00ea1abc151862e80eb14240ca8a2100d21ce47328e7d0dfe01d432485070ca218fc426860f0bee016c0c68fd704fa11441278097111a00c44db8ad6812f03a468440758fee416a026c73923ea48e432889051f2e013470b825b14421d2202dc84d059e1ce428481cb00ae1944482882f1c2e0c5406683df14420f5413f8619047d01265358cdb087501060018033a0c21962001c049032e00cc691805b1a4201240038d1f0006304468d802106660e9423883591ee61f2c26187a70082) (ReplayFast.packedGroup 6 0xc401e807f013a1ce4355865f186a47fc35980b0813b01fc01e803101f225ec8988b2703a602cc426809c81671adc594409d800e24bc0178961113203c407c803d0b12191c018800912aa2fec53a8a8307a204545638bf718fa202c2d7885518f611c435c407f81f20b3401886df0e72375c2808031000e24bc017896101f225b4426889901e243ea01ec60112fe001c497800912aa00bc4b0845d0d4600f4093889901e21aec4298809158e187c5d8403d80122554017896109da1b6c5dc403180122554017896109da1b6c03f803112fe03f49524031800e261c49782e1130e00c407c86470dc2001c03f892f00122554017896108ba1aac351809d092e12a44a291c10d4e0f4401e8d69127202cc35d85ed10dd02ce42988510f6a2ec46fa86b4813b1af480b88530ca61ed445d407f80122554017896109da0274059807e813b261c30086bb10a237d4017910d12c101fe4c3807f12fe03e43278007125e00244aa802f12c213b41af8ef3128a12a401a803d0c3623ba03fc987005e258407c809d162e194c03f40b3869a3c5a04ec3d101f200d401ec987000e24bc01789610012255444c80f1158e203c3dc8834800f03e405a897f007a001c331407f8c0214643cf4007807a03e405a897f0f7607142c48b810592191c35b924712f60a6c0e98007054a0bb439c880c807b03e437280b3059600f404e8146807b00244aa849d0dca02cc16580f9016a25fc32386ab130e00c4281870b1ad224e42c4800912aa00bc4b086bd10a621743f888090f864a3c962834d01522ed403f803d02e6159c2ac8309236a20dc2d382d505d500f61659275027e03b408180ff158e0d4433083d1007a38e2018c0f90b12191c0178961001225544b68df100621af2059c00912aa127430080b512fe00244aa802f12c213b407c86b910a621743f887c3251e0d3405989390176047c4c340bb91c603147b140b381f202cc44c80f9016a25fc2c4864700122554017896109da11744b68df10d7a214c42d80310fe2202440b8987251e02741a68bb5017624e416382ed1bbe0f4458b88bd030e0ca47bb8dfb080d02ee01789610a1a383a05ac0bb001202d46f886170c021b944aa802f12c213b422e86db01f21aac35186b910a62164428885b0fe22024409881701ce049c50289870e720bb46ef861b0c3e47144bd874d0b0e1acc51b828b1531039e05a802f12c200244aa8df10c021ae442984ed0db644fa05dc61700ed02d630b807701f202ce35586e5058e1cfc2f440598d56335a017c0f90012255402c80b508a200bc05d834d06d618043a98944805f002405a845112da01641f380b301f2492c3298955130e00bc0dc834d06f102ee1718a84816b02ec05a8938817703e402c83e7227225142c484fb0c9a1b8c355800912aa28e46b48e53041613141a686010ea502d602c83e7016603e42c48b2103de492c3298c3f17fa261c49783011cf502ce07c800912aa12a46f89139128901660048955093a180427d80f90c9a1aac004895500b202cc44c84c500ee28e4798896d013a261c35c885b102e21446fa877b0a2a3a94826849b05ca0b9c73890bb02e902ce32686e30d5600d40738d6900ed01664bf80f90c9a1b8c355800912aa24bc03b8059006a21346b488e3130e391c4b64059925e0a3403b860112fe00242628059130e1ae452582e110a62e9c4184059925e25fc36c860109f603e4355800912aa1a8c92c88e301fa07c4957896d0a423b2c92b897b24ca1604547845b07a2209a018c45d0d1500b687d896080131adc018802d00b21b843248009013a3d1c7618052801300c44ba8009130e02cc4b684a100b21b84016803112ea1ab435b89390e823b0c5fc92510a7a24ba059c02d00b21adc37086490d5a35a408380bb12c202cc35d88510ff237d40188939016a3e5428c844f125e3ea416a819c81771184082929715ee04f205ac94512721adc7ca910d142a24bc329897b203e014a059c02d228e0c6a02cc0310dce25d2016c02d00630dc4300805912da128405a889900622a144b086db01664ac205ac05912da128430086b910a237d405d80ef130e02d44b08461164902d61b886010d7221446fa80b5163a19342828d630e2210f4329840f1eee18da077c0bb06e201644b682e30252258205dc05912da12841b886010d72214c3d180b5163a06f401a88e312fe0a4449780ef130e21344a4822080b30ddc02c407f88a63a6a02cc3710a0a1adc0188bb5150a271452a8a3f0176083c7ba82dd0636184c5298987023e1af2018c12300b2048c4bf86010c9a141435686e301ee03f4729803080b301fc1b8864d0a0a12c405d8b4d06e6425402c909d06e9048e03f897f113225b425084f30152180428286ad0d461ae4429885b0f0645f440b88e322fe14940948961024624e492c89870a2a152421e8a2521a904a6300915d0cae10f41e88e7481670dc43008899150a2584094896d09421ae442d8817166602cc0bb893881670dc4375811f0166261a094c371150a25845da86010dd618fc44c85050d5a00c439f8f3108be1aec42f892f10a6089c078880910e100c649c8031130e0dc437586bb023e25fc96080fc823f21446fa885310122a144b0851908be443494c84ce81ef00b428280f7130e1ab4018893924b2238c04e8461113219341b891671e62))))) (q (q (q (ReplayFast.packedGroup 6 0x77c7f78bb2823f1454863847710f6030440b8b6b01d504762f88944820f174445090b8820b16dc3084103a19a189a080c6b1130503fe1b18b32810f198c029c08700a5029605280f2810f1ce4043402f8e7600ba07dc14d01f503e65be817e81ef3fb432040f580124982079c5870dd1001e0038984815b3e9c37a86f30dde10240e48f61015a0732077c6d715f103b606e84fc81cf0f1c95c40bd8b2a02f2070c73b01b72db425e90e70ade0f2c44e908300163942062c4ff0bae456444e40ab9cd621d42ce8eea808f0a8c02340a58c0a433441d408b8dde0292044ca5905be277a043c2cd05da203203bc0f109a60ac203ac65f22e2491c0fe817080a700d42bd404f8be63fc43f2828e808f1cf47534033983e1b24619402f8e6a1cf44c740098a421cdc00491ff005e01dc00490730cd6148439b8a37161a00cc8558167008d00ce043802f0066002483985210e6e28dc58686b309ee1a24029804f1f3237fc4678a131c4a219c0b384e507e226ea027c00920e619ac2908737146e2c3427b804f218a011e1ab8046809f1a24027802f0a421cdc0048a3720e62c3435984f70dc60b4c5098e2510ce0fb49534053801203a494f404f806600243598b0d00ea376479c802f0a42013c1f889f2809f002429084f709ca00cc3598b0d00ea37640178815015500ce27b8521001241cc3358737146e4a7c06d8e250066013c272403380124a7c06d8e25096213dc01785210e6e47fc8aa808720e619ac58686e307e20fac029868908a60d5c94e83ed07de00cc6a280bf05a600341438e4080a70024839866b0a421cdc51b90ab009f059c1ab404794263892004c00900a612f422c40098012014c71280e70a42011c03186710a360382023c00900a6389427b8459005e1484044804f0d221c9427090ab16fe12ec3098046809f014c71280e7009e0214034408980a63894073868f0c5a0222023c2a5010a15fc1f5918f0bea45ca004c5210e6e1cc40178b950d2242ac14484f709c242e40298e2501ce022c0238dd914ba002481683f107d60fbc01940098a421cdc398802f172a1a4485581670116014c0238dd905ee09a471388150232116425d828916fe13dc27090c90d1e42e43868539098625140628f010e0e18dc03b8a6d0c1a17d46978ca302b203cc0768009023903162908b950d2213dc27083f11c49011e02984590976022c29087370e6200bc5ca869121560a240b38b7f09ee1384864868f2172389438684c301de0bdc7138269018a25141f580f507e2011a07ac4f70d221a0c71284590dc63e2a023c5390e0e0b4c31b821500ee29b430685f51a5e328c0ac80ed10221d6c0798009155e011c00f8c2a81e70c2c5f840c580a6116425d84f70a422e5434884e10d1e42e40628e2481df148402987370e622e5434890ab02ce13dc2708e2505e6371a076c51d06fe10946ed40e78a4213dc213842d15d9022e02980df08b1022602786711729014e06b8052810f13dc29084bd2415014e045802f0a421cdc27b80532116396c398869109c242ac5bf815d033215fc04385f70c1e45ca043d08b0549014e0cc85210e6e13dc0298089010d014e0b0802f172a1a44855828901ce09a45ca869109ee148427090c90d1e42e4045802f0e6e038c072856b00a648f403b8a6d089e183402040e7972a1a440d6408b805e148439b84f70dc6022c27284e102ba1a443978867056a1a72045c5210e6e13dc0458b950e621a4434790ab031e1cdc072856b209e0fac1798fbf001622748c7408b8866022c338819903121992045c02f0a421cdc27b8b3d009e1a4434790ab16fe022c15280870aca0fac22792890185022e02786912156148459e868f252604ac16e808b018b0fac7a4408b8a421cdc27b808781ca15aa017c19b018a148439b802f0e623b2c732402f8a423b2c0458e2508b2031404385210e6e495c7328c0921160ca434890ab005e018c1358257089e184c53a92ac805f14840629257005e038673d8670811738940438261151100be71285210e6e03848808e5b0e620984045802e81c30b3c7128459018a148439b82f11cca0bbc7d6808b01c103160cd844b1c49021e04380e70e6e0b34290882b0c4622e408080c505de03b47d6827f01c3038477c40ed85024782043c82b09ee021c92c40e7859a1cdc6ff90aa818b1cdc88091ef04fd02ee23f84870d3e118c14a90d4814f181405340b58a023e62059c655051e41dc83d40b19912224c65c40ad845a02946eb409d964633ea03fd20112f101564e9888302ee1c8a01ec2c904864a8402a81ff002d00c61638eb2805f1a444d1402d89be37ca004c06d00de32b2003c6a30012255401789610db611742768007125e01fc49c803112da37c435e885310b621743c187f110121e7440b87c3251e4b1401e802d013a02c4056850f099e104c2a440ad81ea03cc01080ad1d7102c60bc90191595027600480311be201fc3008007127224bc16c82730ea100b60178031005a25b201ec0f11c1e05dc092850f0a260c2418682d9043e2a9a018c00912aa1274003807f127224bc004802f0d7a214c3da87f1258a18040188ae7113100c601e80f9005e002401886bd10a61fc4947834d176a4b14054880912c2001c4aa84ed0e6e191c3558f35031e089c1e890f9158e142c0768f2307e204ea03fc0f9000e) (ReplayFast.packedGroup 6 0x3fdc3678f1b0dfa03c405d88c5032903c6939895b0a5a25840ce896d01e233ec0a78198833b3fb4078c2f91ae2321c00188a501e21ffa0cdc00701ba2d3a0ccc07f0e4641e44e94197993231b42658c92832b12d45a683692536445c28292c2832713ec4b041918a32487a0c5c353128902d60c080b482f7165c0088209052605ec59090a88313165c008800d1f360d44169418783ca000a0c1c3a512890606354800682ff1a9432290dc82fb1e445db409d813a33fa03ac64b00e905ee1498bc282f303a4000401995be006410b8bdc82eb1cbc21c872c82df122463541698cde41d20b3c2c91c5e4a1481a863a82cb0b2c28b41618b122b7478a8170829b0534125868482bf1b7c88140598a02022c02c415d85fa29020adc64d16a9056621c8729173105566bd85af19ed053e7f680a8827f183c01c861081f728b45cc40ab85c20a34352845b0a2a1dec24c80ab10850326305836b231e1a3c36840b1896e00c2057c58d0df2438a022c16702d2422a01cc4bf0061009e14691ec80332b7c10c821b19cd00067868be300320174030806b010a020c0408d951aae032401c804501be032c0138cb918aa366c2a38be3015e046405888e10e2a130c6c7841300021f9c71e4001a00e1d6c1eb8001232102be0a58a97003e3d546bf4045803200e406480811972020c6ab808500d63c345f18e29184601146f28aaf0eba1d7c3ba878d01f635cc0a78c5501d6023c0a58b9f027e02bc29c830308da26043b684c0829f2f8c6118aaf0ebe1e346ca80d51b36151c11b814f1b3e229c38a8d7f074a1c0a064cd89003202146ca80c91b3605461cf89448193006401c80851b2a10540408cb90106355c0358f0d17c6035406f8c551846052c2488d9f008a04fc5578303060a1d646b987d910ae09346d140459aae2f8c013c215043a3bfc7ba8cfc803300646cf802702b23622013c0191b3e00fc0138f0d008a366c06480cf09163152064cc231b362f8c65c814f0a8223f2022c0191b3e00fc0138c23233235fc007800d1e1a2f8c0728de5071a1c5470e81511b1e36540648c88803300fc00780191142362200ccf0d233200fc005800f004e011400c8d7f16be05546ca806d1b3603942aa8a090276142472f905b02d21c1c08b84dd081901b61cd8944808b308c6f280e5019e366c62a88a1091a362200cc03f001e056c00c838d1b11006601f8027184646646bf8019001600347868be30662057465c806d008a32240b48111202a130c6c7841b11460f5a022cf0d17c600fc00691991afe009c611815d197201b419884c919fa0064048815f1b36035462a80450eb23ecc0d18d730fbe000a0afc471179505760728d9b0b26450a0adc435085636240aa8d9482b312246cd80d5092231520aad199026635fa0a8c41100ce35fc5f1842f086e10d42148d8f1b3e36541998071153e1d643e283d90c2e31d410982b91ae6056c7ab90d30005050e0958ccc827f3c3406f8be31c5223b461141398d5e001a09bcd9f0b82361a09acdb71a5607946ad407d85ea01f2099c399128904be25e8030825b49ac11d412b9efe090a092c017225a45aa091c3891221047e07e897e820b0c6414840ef890e00ac9334031854600c2076c1a9240d03162a0836c81830774033904a8153434c7f7823a80f7017c7c2404f83a625ea018c031020a1cf471b85ed1632211c4c3897f06be01ec4ba828f009e204c4718879059a431c4b680c11dca142c16a871680f700c44bf8847130e041439e8e370bda182c4a284db12da04940914031820a01ec39e8b191c6e02a416380c512ea182c59a8b27006225140e9838101da304a062c0a90e7a1b3c03d868f0d26211c4c3811f12da0b1c8ba84ef16a613144aa9251093203ba054c1050e7a1b3c34786911632211c054892f006225d42bc80c50182066c06d82b32062168a062c6a5051a261c170896d0a2a39ac22f812c80631cf471b884700622ed2054c73d1c6e04ac06280a912ea25b430585af024502a603d88470152261a062c73d1c6e211c3ab80c5130e2264497897512da0abc2d78a4512c104ae39e86cf0d1e1a4458c884702561d5c0628987113224bc4b682af025b0c444b0412b820a15e403d88470256047c4b6412b8d4a02a44e38a330dba0a3434040a9925e40844aa4047859e011a018ca930efe02a4548803103e504a66e68de30b8634ca092c73d1c6e066c07087090151048e39e86cf0d1e066c07085a30e0a18842db40c58e7a1b3c34880c51c6d047e0cd850101c1041658c897a8183066c39e86cf0d1e2c6471b90b70ade15b438483cb015214cc082407b963201ec4bd40a995261dfc196407b8e7a2c6436786910152048c060873d0d9e1a4c58c8e37108e04940e9800316fa077c8798fed03b63fbc08f8df7001a00440f98493059a24c403d89a112022b7c0f88a2e824b030439e86cf0d2638dc58c80d116fa077c8798fed03b63fbc08f8df7001a00440f98493059a01ec4d0897f0caa35d444782e111d5048e24081d30e12000c08fd0f31fde0c92060c0c1108e261a060c0c11632074c00190f31fde066c0f940c188da11444b685150932116c39e86cf01521a3c58c811f0ca619544bf80c11c5a125416a82e10ffa206c2a5817301d60c9c5bf82cf058e0b344448f191375030606080eb02e62d9416a829d1a46)) (q (ReplayFast.packedGroup 6 0x1540a1d2231fa200ac2fe91950e0e293c76d413f99ee04bc6a88f0d0472434c0f08002825f00c407380d514163d4c12f8ee081cf001c01880e70d6221ac36786f90dfa3c3408f8241000e039c43586b10d9e1be437e811f19ee21fc6c882211105047e0a181ca81cf001c01880e7108e47a41c9839100ca28b400980c71dc1047603084c881ff10dc33a40e79b063c340038d91046e01b44238d7b17c246640188d951af62a4c6a8805f0f5a18446cb81550b5e08740f0800303be039c275921f2092246205bd12d03fe4872053c4b7000d01fe01881cb00fe487c1418cec814b0d2469d4059806224e40188007014a03fc08e84b70a0a02dc39a8009014e25b4279817712ea0884352811f00b2238c03a81c51ebe464c497411f8a0a3354578411d800e1de439a898681ff25ec00380b7096e39fc07f859b0176184207fc007016e178c004896d096e013c4ba8b030f0208941108d2c816f261c052c0311272001c05280b7095e1cec282859300220b7c7c98bc907ca05cc0e290e70ade24bc8838ec9042d02de00384af0e76142c28c9233040a095c85240b1a1363cdc88640a592da02ec28a82211322022e018893880b33a3c50040479fde000a022c51514ad00e602082be8063001c02c82cf031a1cf4151832d04e204bc0e380b7008e00e40228b5312fe00c40a3897511c624bc08e876a8063001c7558030808b001c39e80450365016602c80398072001a02cc13f00b225d404580070c9a20f4871408b814a001a02cc13f12ea001c0e780b1023e00c424b808b00b222644bd8987211e25b428a819304a61fec3fe87f11012206c07f8b66816302c44aa411f8162255408f81cf800e0a8c00385e30353013c001411f800e06a41a680b1025e11444b6897b130e001c112845b027e00c424b86d70a2a3d943fd87fd113225d43f88809178e206c3268475023e152407f843d04a106a600381a9025e25b20d4c13f130e001c2788031092e07e428a8e85035208944b841a9800e00c424b865306be06a458b413f800e00e400382a3023a04bc4b680b108a200c424b89551132116c0c5847310521fd43f7897f100a37d409f85a911c628740e78193130e44340d48a0c827f001c151812f12da02c44aa818b04f6166c09f427b800e02c44aa8031092e1db4781898712f6145411284f4823b001c2f6811d1e0625ea13bc82d12fd09be11a897a816302c40034005800e001418f426d800e1ac4302858d129a425a135c1dd03b6018c18e426998ae36842458d9c84c3143424c8a2b1b4102f633680bd234d08f62f988fa83230a0c67781911a190436433810d047a2a1a12dc68f032f1a4c0ca40c5800e211c0188cbd131208846c240ad832e03140568d07099631da10bc14d042e0fac70142598426135212bc211040909561128d8284a708948ce4205829a0812109c0631d25081e108840a83530f445ed821082eb084471c410d950e05d444d4069a4ee06a4950405183260b24121803d00a2043410380690426085a128c19304221012127c0110526398c0d59093224d08b6391888300fe015493641299b6204a447a40718ade25cc10f405780ae1f82037c07100de30620d1c22d01f31d0c3ac4005849e0d9c1b785ed01f21ac42f6894d000a0e3444880f2800b17b41c68715221225340338ff3000a068a127c47b08f20cf207cc6b11f12418c2c385e701f21bc437c911101b108161028106848f05341028480848b0df44a2423f86fe251211bc3a3128908d62fc8944845f17fc4a2422d869e2512114c3551289089e1d48944844b0e044a24221893e251210fc4c30a6d086e261846a8227130c08941178986045a08ac4c3022908662718960842f139c4b0421387be2582108c3e712c1042e0858960841f137c4b0420d89b22582105c3e312c104360868960840f11a44b0420589f22582100c4f712c103160b980c483f312640fc41198dbe04620adc50502b507f629d922683f313c41bc41cf839e135a0b7c16f03fa07e43b041fd8b7a1e520b7c16f0ec2122c6ea41f98e4e122c2df8dd283e732c43648cca83db0f3c1ce8944830b07541c7414d88c22582039c0730299050e78686210285057648a827513d9046603086e502b9044632882c9040605ec93b410789c2258207acfe712c102b66678ddc808b0114167818d00ae1bcc37886e10dca421c2048140808b1bcc167818d008a1bbc0c686f30dc61b94167832900ae0612022c22f015a0502005cd7d1af2132c6414009897a002439d88470a0243d2004ce7f108e1abc39d8009077a038c2ef8107001e22749374009908e038c4238e7f001207b41e5889d01ba2514786800b0232011409d8898808b0024357804522b603d44b48110823304642b18045022107c6382894083db1cec937418192c21b8c0d9415f8302057a096c181025907560c08296839f060425641c983023d3a0e3c18120b507160c08f98837b06047a841b98302172a0dbc181228906ce0c087b6835b06044a141a783022ba20d1c181036506760c081b68337060411a4199830239320cac1811c55053e0c0870a81b3060435040bb800e12cc5a780d90176037442340d9800e12cc7968691169e1cec06c88dc8177001c1b48deb017503c617c8667131e23d42868d2e8177001c25980311e5a118c3488b4f21322c0c1b485050336) (ReplayFast.packedGroup 6 0xc2423d8085001a004403080150a0a01e420580a3027a020400c8197025d00661448eb300ba004408b8085051e01e408c80830dfa07540958141033a06640f98019055233c2184c0850a0a01e423f84870d220374303812e857b0044006813d041218da011c015001a44b4008813d0412008c15e43038e12093c0c94071a44a261a019c2b300e2087c0198bef04420afa180c011001a33440e8806100ba017c00a802d071a442c2f090d313190bf6017849905350bee03091cc821b00240f38139002a0044086821b22390be63f690b514b500c600481e3050e0b1c0188f210add0ab60e382bf0ccd08f614d818b05590016117800512e900c601887f2845b00c411e419180620642086c031021907ce018822c800f07cc00342f780621d12094c03102510466018811880130024003415d806205720c4c031031103c601880f085e700c44c44169806205a20b3c03102cd05860188161000d02be05780068193032400341018202001a178d1a1000d0386070800681b7036c0034075800e00c403a402f805e001a044c03101110bbe018891a812f025c00340f381e6001a176c0310e010bae43f800685cf00c42324171806205c400342e59076001a171c0310c850b8628f800685b700c47ae42d98062453a169c03123790b464358006859f178c00342cd80624ada03ec03100f90b2e01888f8858f00c451642bf8062263a15dc03121410ae60189284856b00c471742b380622292158c031217d0abe2668006855b00c447d42ab806223d2154c03111d10a960188a0a854700c4391429b80620b6a14cc03121790a5e8b28006852b255c003428fa1ce001a144c847000d0a1e0188980850b237400342838062262a140c4b9000d09fe741800684fb44a4003427ba222001a12fc031167d095e75f800684ab1db400342539cfe001a128c03105110926745800684831b4c00342398ed2001a11bc4bf000d088e25e8006842f38dc00342058d96001a0fbc6c7000d079e39a800683c71cec00341d98d86001a0ebc6c1000d075635f800683a31ac400341cf806222aa0e3c03105f1067e018819e838700c414341c180620bda0dfc031126d06de01889f0834b00c44f6418d8c0a001a0bac609000d0596018828282bf182c00341558d92001a0a3c6cd000d04fe3688006825f1b3c003411d806227da082c6c5000d03fe01887b2806714642868a5e801f001c0108105186e00cc0078c2d01a612345f9406f8b5e20ca015c0071522017c01581d703ba18148ca400f820a30dc0078a9100c23d52007c0070042041461b8033184e01b461685d9182a003c60c82491e1a076403786c315420474071803f01a6301c02f806117e6052c09781d5068a0d0c1a08c31027e30e42e886710c2203fc5c0815f176904fe5508ac3083e1d64553801d042a06dc606412f800e041461b8033184e00fc030806d071a30b208ec007001e30640828c370066309c0368c2d0bb2305401481e11819003e0038031184e041461b803300da30b45bc800f0c860e32082c11d004230b411b8104823b04748cb8c26823b0084113810581d230ca07dd183000d03e60b2810481cf00c407d40d5800e1cec280926f237215aa049c18b105901563248174808f1924128403b840215aa011c70704cd00860038055097e211c4c380070062015425f8847004618240108cf7012600ec0238d968127001c01880550046182c01080d519ed00ee0038055004618240108cf701ce417c1af8653038606fc0e0864b1f3603e400180931a8218dc01d83c7077a07dc09e8d7b1b061e6c04683310e9503e60038055004618240ed40e7800e0154011860b12e9011e85e8d5103c2429c00140239b2a00c40108cf703ce078c6a88f530005008600380551e36001c02a902700422dfc0038055004636543058c4f0c4e12fc6c880471b26233490a40478916313a011c03100422dfc7f6800303ca35447ae891b1dc1008600380551e3600846ca80231fda000c02381e51aa1011e003803100aa3c6c25f802100463fb400186d10d2636544238283217a088c7ae8d9705863da42df88f51ad9008e00380550042365478d8cf703ce078c0238d508043001c01880550c16008467b802301ab0a0c3918d51071215da011c0070042015478d80231a82077c0018093806233dc0f0871d1aa1008e0188215004233dc02a8c85034a035400181e11aa20f1c1de8a0b012635ec6c1825f00460cc46b6874b0f363db206ac00700aa12fc6c88f1b03b609ac0ee8015189e019c1ca9214804300c400380550c16218431380d5002e06ac6a081a10396049410a84bf108e32141e383bd1af6360c198809300421d2c3cd8f6d05f235b2010c00700aa12fc6c88021183e032c2468c4e8127024c0488c4f0196307a06ac03b00ab015408e80e7027e03e413683931b06000c06a80df1e1a03940978c4f183e2f849108cb31aa2023c00d814b04920554122814682ab04fc0e88002828f08fc77440f9800e015407384b71066189c0e58d7b071a08546c1833101aa037c78680e50052313c60f8be1196607340478021155e068407c413f99ba015602a812f1aa10156003803100aa02bc67b81e703c204fc6ca800302ba176412a413f800e01540578cf704e2078400181df1ced015667b813f000e00c407384bd096e037c78680e51966))) (q (q (ReplayFast.packedGroup 6 0xa2485380bd203500be03382e303ba061c6a9402d8a161464100802383c615ba00fc2251b0900761098b388037362c3878d6a8033085c144802f05560a6c24c8d9d1b0a16f46cd40158102078c120812f0efe1324575400f83c622a2003d1af023900160118005010602140408015003a0bec0038cd3199232a40368cc3009616bc0158c9503c2327a003c2fb010a00140038019003a003c016801b001a017c02e8081063a004400a912d00e60a9c03581a100de048400f8db11ac2319c0fa8d47035609446818c8b109e010a016c085003a01e40408007000a004402e8015001a44b4039804d17d9007602e8081010a001c002831d00220054006912d00e60bec026801c8033004402e8081010a0054006912d00e602fc02c82870031007e008805d010202140038015001a44b403980050099007600e8033002201740408085000e0054006912d00e601e4041806b03420124016828700b202240998c6117d230bc00f808f1f72068c5e5408998be2f9c6dd8d5d02961054614808f003612446e2824502b23ba41268dc880930074019801100ba02040428007002a003489680730046001403c808300d6018402f804b0b5e2bd40c6802b248606ec33881ff052202fc056808917d2012468040ad9836356c5ef8c4902423ee4128884f190102260448bd103c22f5a044c0491a16338c60785c321f9012610e88e28067008c0028083010200540198ccb195604cc662804b0b5e00ac64b81e1194100ce00a818302a23304653804b0b5e324401581e119390076008805d010202140038015001a44b4039800500660134011800500f2020c040806b002a332c6558c3d179a04cc20a824b02ae33143ec804b0b5e1d6400e8c9680670044002800d000e0b5402e8081010a00548968073003202fc011804d010601e40448133010a0124015803281132fa46178d5f02420c140e7407380120a3c384915b04bd006600a800d01f1001e011800500f2020c040805f002a001c004828900b205c47b58b7d01a600640398089009a00ce0568bf5177a31840198c48815b0a7468b8c1717ae00cc6964089809a30f414e8ca080e702140408073009a334a039c079010a01bc5ea829d177501be042800f001a04840268dcd1ac208fc039404d8692088450f4019800e008c00a805f02e23dac0f3813900ba07040028079010a00b402585ad031a0b640868193040d001e02e805f0382008c0028079010602140408061002a006406e8007031a012c1c6802d053608f41a480499b7e30a46dd8d5d198a2f9c019c415024201ca016c02d1b5a36c40998da8805b00cc6d5806d1b4d001e00c80d30046001401680850102018400a838f24de001a019c18302a23692003c05f03ba018433a805d038214d41568cbd05360bcc24c81291ba2150c0034019801a00b400280850102018402e8015002204bc1c680c703a203ac05f80fb0a6a0062016c023000a01e4042801503ee00b4168804b0c0d00b6042802303ee0014041807900ba017c0e081dd0c0e01bc8e582fd2569008e0198253000a01e4042808100c2017402f801501a60a1c0118049071e19d40ee81ed00962984326804d24de14d4016404d802200340d589a104a60a1c08c8061002a1bec0eb840b0332028c106802c809300140428061002a0e340e882050df207b4157804a804700cc006801101ba094c04280790232020402e8015225a008c0e88cd1040a036437c86fd14120c0412f402384a600cc0068287002a02dc89680d3000a01e4042808100c2017402f838f004607b40258a610c9a0b4c37e870908ae49bc20584510a6a0f44333804d04de0122026ca5f0112013436b82f910c500ce1298005010a0204030805d00be005400882410472085c09f838d0a6a1be437e869303da031c025906d05760062002c083010a0204030805d00be0054008800d0a0a0a3c002824700b214d401980f5021e037489680ad0472085c14381dd00461bf405b82d318e102b600a800d00220174002824700b200cc030808501021414147853501ea043c89680dd029a11fc1b88011001a1844668819480b303741444033800a02e4123402d8cce0aac0b78d2e80330a2475980c50559001603c808502b6018404280810a0a0a3c02e8a8700f20c2400287070ca20fcc00c8887028a29e402c81cb13a602b446040198612001437c847b0032037412d812e8033001437c80dd042d001600c80dd0032018400a80850a0a0c2403c840b01460204147805d150e0e3404188870d222e8c016827b0dfa04ac0bd8005036204c47c3825301a603c2002c02d04a60c2403c808100ba003400a88871746018404285050816028c13d86fd010604ac1478691002204f4543838d00be2684133867319ba07cc0028190805b017403c8081001a00544438ba3010a1414205802d00320184051828f150e0e3408c81f7029e18440c480d3052e3cf414382c50066199a00cc00d0022018400a80850a0a01e420580a3027a0204147805d071a020c02f8289022e00644438691174604bc37e812b02f605044d082670ba6047c7bd4141802a01841c681b10262427a08bc289001a004409e806100ba2a1c02f82390cea099c1a881b1018e03c200cc30908f60a24006801100c20054042850500f2102c051813d0232017c00c912d04120af40dc82668033) (ReplayFast.packedGroup 6 0x72c04e82a311060b7c29f8d708023002c0e580070a7e220c2448cf480170054022804d0512002c16d82e301060bbc80280110026009400c921d0d260a4c097813f05da057c666402580160054171804515560ef42e780608033000c144806d189635ac2468d6e80270044005808305c60b6c14482ef008a0a64026800301962dfc06780c7027626ec009810905660e547ff88c88023002c041801505c60b6c802828905de0a940228299009a00fc0128231046600645118257005e032c05080cf16fe031c60e82c10022004c1ca803907960f1c56d85ef08e2287c14d8cba807300fc144821700821bec1559057043100be00a800b0106009416d82e3054a08c4119801904ae0a24177803f008a0a64511804d005e04fc1de83cb0176447c010819f135e02fc0848072805f002c022828905320b6c01f82e3054a08c4119801901064014347923d06be09a200cc2890426087c0f182eb04020332005c015009a0a2400c803907960f1c00581e3025e1a34349868f04ae0a142808651012e0bfc71d80cf01ae058c202822b1dda10c40dd8d81043e082c00b400b802a00e41e383cb0032002c0f8802e8017005401c911f0ca200f402c8451000e0f2c01083c7077a00640228289004a002c02a822b00ba011c0fd8e91009601444b6828904c10146372865103260864202814f0216082c028404b9136039c0c984050542082c8974047800e0084144805f1136011c025405f8512001c156853f1b0e1234629405d800e0114144801d0cda387c03e82b9055a151c29f8cb680ab19440038045007e0a24950823b025e1c241648ab90d1e0f4402f866d0ede10cc02a80630226017202fd2a1025e1a3c022923d0097017c035400b804a00f402c8007002a00e41e58021078e0ef40af8019009a00fc14480cb019e2dfc037869303aa002c16181c7256a0afc025828280bb194c00e80b10431002e34786930d1a2dfc3288451000e0a240108045009a00fc115814f07ee064c1a5889b00160174329866d1c3e47cc1638017011a14644a38cb71ae230840a9811b11090176144889b0d1e2dfc003803f0c6a01e40b5805c80f30a2444d8007007e0ac402e406f8ca20114144812f0dde1bec9508405033a3cf403780d90c6642ba037c007007e0a2404f8b9b002e031c174820b02da2b6c02ecc1d08e2098450f403d80b2001c00a8039079600841e383bd0032013401f82890d221a5c34d869f025e1be437d86fd2542090c03c8025080a447c0e48f3d007a071c037807f222a017203fc289038e001c4d7825900e70ab429f889480df06b405f403da5421bf437c869f03f600f40ff816702d2026c4d740598176005201cc019009a31c200cc015008a01341448059042e04fc12086f90df61bf434886930d1e01cc2e78e9f1c0643c40d5812b1e160fc422489dd00de026433681c70032041c01c8d7080e7016410b86fd027e1a3c34986910df61be41208029002a01340018045051201845e780bb06d607340d5812b1e160fd44ee866d00de071c00c8d7303ca352a037c1ab243a093c073810680c3085c37d804503da4324191405980520054022803f0512057c1e583c70c4e21840e681ab00b21be437786fb0dfa078c0ea812d000e02ec202911f2422086c107820d0422049433681c700bb017456d4059805200541e383cb00c2140400a83cb078e0162036c1d3055501860978691000e380c00a815f039a06ac0d78861008a00fc14480591ede14241fb8193060602fc08a89dd1136071c005866d00bb3074238895480b304bc346819b005f19442074015808a0a24786802f0002078c12086110c9e005406d820103e21324299805d00c2087c007402f805e18848cd812f042e1a3c0618610809b0134869805900da0744168812f01da4a82036c03f03b60304853826b1f3601ac02f835f1b3901ae01f835f1b15017e01f835f091a315a02cc2db05c63ff2026d0d301ee0744168812f0df21bf413180688097151c6578471180101262d2857912f501160e8823902ea04bc0f180008087054403680211d3e353201fc289130d0036006805f007d00ce14481dd042609ac62940019e1a001c1448043008a00040a880331c620082022c715061d00ce03684891af9000602180071aee060c11380210002227400680328087001c8cc80050067164c0264007800e00cc0e8812f0dfa1be411c817505a2354c786811f19f2090c1c482e68067001c11c817503a204bc017c2e30106188478682ec800f0a240038d991f86084c00e81c31b3a00cc6a1802f023a01146c680430c4a29ca017c289000e36647e18213038600746ce802f008a01241af40339aa6077c00180332396079401481ab1b36057c0e64049962e010c0ef91cb00523702022c2891f8610c412c9252808718e431e86f90d1e04ba017c289000e36647e1801d1b3a010c44d81a5005e19546cd81b71522011a021c2891f86084c2ee8abb02da077462840078512001c0228a6e806713248e54007805e366c0038b7d01a1001e28580331b0a48fc00390f31445001e0178d9b0512012402186f90e0e04bc34990f31bd2001c6b74043851201fc0ef8043025e1a4c8798d6f243a001a024c15f0449010e37e81df00fe02a4725806880670304068402f805e00cc6ce85bd0b7e36148258002806717b410b86f9046a)) (q (ReplayFast.packedGroup 6 0xc00b8011001633b400781010691003e00080030022022c00683e502ca166c0e5800b19da238c36b802b24a2005c2f6861112f6012483284e908a211bc0b983bf19d5003600080270006005c2cd8955001a194c00d897b001e24bc00984c509da0602009c0010ca225540018011002e04040c5808b0bda20b44bf86e122ee2aa40d981ef07a208440098898801f00040018011002e006c4bd810112aa17b401481bd098a003a006c0270e1a000c00b8011005a01c4010800d020200044aa818b000600442f6802f12da1404011850b0e2e21d441187f11d2e25fc14a84c5014900be00081f912a90086013870d005a01c4497802112f500b60458003002e1b940d980b5038a064c44c896d0a2241e2014c6530036407c4bd4027930e000c01481750b360b84013897f1ebe000436c800912da114400185ed0d4a022c44c897b0f321e1440982d5238a194c1244027801225b42cd808b009e22644bd8177005a09c40888027125d00b600185ed0116275c186892f0f8205f417a402b80022552014c0010052062c4aa40298002166c00186110bda261c004807508a209da012c15f000500664c3807112f6013c497801b051a0eaa009c45d00ed000e012808b05be000c00c801312da0bc401681d1006d004e000802501160b7c4aa8003219e2eac5ae889902e641f2001c003005200ac111818f050a004a015c96d004a022c1f2905880530094015802912d900ae00181cb04460b7400940198006040c00c8975113200ac83482e48057022c01282df12f6013c00d8713075621dc43e867d104a1f0c8a490e11e1208d44b681730509006601a897480070004018802b045e00dc1408451046e04042cd802f004a1b5c00c803301fe039c045895512da05fc24c851511c6000c2ea40378be625ea019c001006600c4015822f0502114411b81010b3600bc01286d7011625544b6817f0932238c0018134806700c4015822f05020094138808b20b225b2018c0311f1a25d2018c97500562b84137402b805600be04582df004900ae015802d05e21a3c0e8802512f6022c4ba801b1f2245a41f2402d85e20744012897b009e006c3d285c680570004015801908a2009436b802d01160b7c4ba817f11c600bc07f9238805f0004228802b12da00b4012808b05be1b5c4ba817f11c600bc4aa845700ae3d7c00781fd046e36da017c00112ea255401280ab125d00b604580011fd600ac22b8451004a25fc09380b3116625ec079801c805725b401280298116433c44c40258032261a010c5f30af206d200fc01b0129006600c8252800b019c03281c104fd000605d80a7003e14140009199000a03ba00fc5050002121a00ec3e50115006e04585bb05be006c00e8275009e08d418387c10f2207aa00ec2370caa25fc00d821505be16ec3298275009e05947c981e90a2a14644ba896d164e40b41008d1504ca00c200dc6550ca6006c16f897f12ea40b42c488e303de2b744978fab1d763f3a00dc6a50af2006c00e828d0516166c3298021003e24ba010c5bb06bd007e38688e30592080c56a8f9b0c9603fc93b401d8dae21243d5880680370b7c33f81d3100e0a7c3d78813091e1722000c0dd000100660748000802f07dc000401583b20002008c1550001003e4bf809312e900360718000800f0b8c33c40038dfa1be4869806904ba3cfc17b40018022022c0068003000e000400780150002029c00d80170032059400583e519cd006e0578035106e2a6a00ac26d002a000405380e51e1a037c0a14019859a27fc7cb833b133d005e01b81ca802b0004007c07b01ca3c3406f8e9f1b9e3f42001c001014e000c008800d015e3374136400d8352004400640038022003c003800d0006184412a81d312da25f40d290cf112d00360ee800d03b5004611b8000801f000411b8001001e04144ba822f02f1003e000800703a2051c0ba85ed08a2125c4b6895512ea062c04588991a7620b486787f112fe261c40c91d5052d001e11180018002001c12083cb001d001e000800f0796001a005cead0245001e0038045001e0a2410b813f0dfa1a4c008837b0912005c001800b0856039c2ee92c702da0062005c015008a002c09b815d1aa9005e0038011091212340228032802304fc34982170dfa1be4022800b007e0a24008815d002e07740ed90f30182429c6f482130b66006c6d7822d1b11005e0088003002e07946c44017808a173c0074011802a011400785cf1a9d00060088000802b002c0b240118022002c0b28045002a005c112815c802f010c6a94015801e01147c78d871b0a078c0978691007e122c0168519189a15845bf82188023003c2ad855101c1003e022801100020044005800f002713247508a750052001400b400f8022002c0b2800f1aa6472c0ae80c1003d003e0108011002605440c180151aee22fc00740158482078c008805b0efe15f487f802b0005004e67c8151030633d47518cf28023002c01f8165002209042f6815f0396004c00a838919ce057400e80d5059500765b488211bea404c045401383c6142c28c803a8023008406480130022002c0e58165007e0a2400a838919f6339c109801d02ba077491a401585ce3e4c0df4013801605940608013072a3a841de8c70802710dc21a8289058e004c0af8217027e1be43478bcf0b61004e003800b007e) (q (ReplayFast.packedGroup 4 0x6344bd4001801600040128974800308d4000896d0012022c00c898680030014329801b003e000c00885bb001a022c4c382cf009e001c000816107ca059468b40018002000c008800d163e194c12482d508ae005c00a808b00261e148828898802725fc32982490dbe18fc07e861d0c36069c0c98d111a620adc13e81c90145001e000801f0006004400685bb0036261c167804f163e0014329824908ae14e4228808b02e224bc1328fe5205a436468840058002006c00180150022004c11a853908a2022c2dd800d000e25544c3804f125e1b7c167800505ae275c1468e4f1e4a06d40c2827304f21ef40a487ab0cf6160c2c28d2d0fe211cc23a8383045202447744007803e006c2dd8003002200344c3804f059e34e40038d17003a14e40458035010e22640bb8ca105720ad4338400782ca014c003401b8116004c11a80198036074c00c401f802616ec308800280330b7c00c4013804a003a006c00b092e004c0048253001a25b2009c9870026238c001800f031a022c00f897a8027000c009800e803341ec1d588770cfa2eba009c987031a17b4045897b016625fc0438018801f002c4ba400d92ea00040af893e8017003c015800d02ca166c0e5808b07ca000c008800b130e33b4004849912d9003e015800d02ca166c0e5808b07ca) (ReplayFast.packedGroup 0 0x8003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31482 : (runProg 6 (evenMask 217) (s31482,get4 s31482 0) p31482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h102 h107 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have good : Claims4 f s31482 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1056,Z5670,Z1056,Z1056⟩,⟨(R u102 Z1966 102),(R Z7072 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u20 Z2686 20)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4924,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1229 u84 84),Z5950,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2185,Z7349,Z2185,Z2185⟩,(R (R u57 Z2948 57) u59 59)⟩,⟨⟨Z629,Z5276,Z629,Z629⟩,⟨(R Z1605 u91 91),Z6368,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z7548,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z783 u12 12),(R (R Z5413 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u43 Z1773 43),Z6664,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2518 57),(R Z7747 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),Z5772,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R Z7134 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2731⟩,⟨⟨(R u65 Z428 65),Z4975,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6152,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u43 Z2248 43),Z7419,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u121 Z2964 121)⟩,⟨⟨Z663,(R (R Z5311 u56 56) u120 120),Z663,Z663⟩,⟨Z1651,Z6436,Z1651,Z1651⟩,⟨Z2430,(R Z7592 u28 28),Z2430,Z2430⟩,Z3247⟩,⟨⟨Z811,Z5550,Z811,Z811⟩,⟨Z1824,Z6888,Z1824,Z1824⟩,⟨Z2579,(R Z7767 u28 28),Z2579,Z2579⟩,Z3525⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1127,Z5827,Z1127,Z1127⟩,⟨(R (R Z2053 u38 38) u56 56),Z7204,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u62 Z2777 62)⟩,⟨⟨Z493,(R (R Z5039 u56 56) u120 120),Z493,Z493⟩,⟨Z1497,Z6228,Z1497,Z1497⟩,⟨(R Z2289 u107 107),Z7461,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3104⟩,⟨⟨Z702,(R (R Z5356 u26 26) u90 90),Z702,Z702⟩,⟨(R u65 Z1698 65),Z6504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z7647 u28 28),Z2461,Z2461⟩,(R Z3315 u120 120)⟩,⟨⟨(R u20 Z877 20),(R (R Z5581 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u68 Z1857 68),Z6924,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z7809,Z2623,Z2623⟩,Z3616⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3868,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5852,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z7274,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2863⟩,⟨⟨(R u76 Z588 76),(R (R Z5204 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u27 Z1566 27),Z6300,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2342,(R Z7491 u28 28),Z2342,Z2342⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,(R Z6563 u28 28),Z1740,Z1740⟩,⟨Z2495,Z7723,Z2495,Z2495⟩,Z3378⟩,⟨⟨(R u20 Z971 20),(R (R Z5635 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1900 102),(R Z6996 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2660,Z7844,Z2660,Z2660⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3735,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1067,Z5693,Z1067,Z1067⟩,⟨(R u102 Z1973 102),Z7078,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2700⟩,⟨⟨(R u71 Z369 71),(R (R Z4938 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6048,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u43 Z2194 43),(R Z7360 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R u121 Z2952 121)⟩,⟨⟨Z637,(R (R Z5289 u56 56) u120 120),Z637,Z637⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6392,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7562,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z791 76),Z5509,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1794,Z6680,Z1794,Z1794⟩,⟨(R u121 Z2538 121),(R Z7752 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,Z5778,Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z7148,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2741⟩,⟨⟨Z440,Z4987,Z440,Z440⟩,⟨Z1459,Z6176,Z1459,Z1459⟩,⟨Z2256,Z7439,Z2256,Z2256⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z680,(R (R Z5333 u26 26) u90 90),Z680,Z680⟩,⟨Z1656,Z6452,Z1656,Z1656⟩,⟨Z2441,(R Z7596 u28 28),Z2441,Z2441⟩,Z3257⟩,⟨⟨(R u65 Z840 65),(R (R Z5563 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z6892,Z1832,Z1832⟩,⟨Z2586,Z7772,Z2586,Z2586⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z3835,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u7 Z1135 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2057 102),Z7244,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u76 Z573 76),(R (R Z5048 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1535 126),Z6244,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2308,Z7469,Z2308,Z2308⟩,Z3117⟩,⟨⟨(R u7 Z707 7),(R (R Z5362 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6520,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),Z7686,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3320⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5586,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1862 68),Z6938,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2637 u59 59),Z7814,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3876,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5861 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7288,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2868⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5222,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1581,Z6324,Z1581,Z1581⟩,⟨Z2348,Z7513,Z2348,Z2348⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z746 71),(R (R Z5398 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1749 102),Z6584,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2500,(R Z7733 u28 28),Z2500,Z2500⟩,Z3385⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5642,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1923 u69 69),Z7018,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2664,Z7852,Z2664,Z2664⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u69 69),Z5704,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1977,(R Z7097 u28 28),Z1977,Z1977⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z4944 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6068,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u43 Z2207 43),Z7404,(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z647 u69 69),(R (R Z5300 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1637,(R Z6409 u28 28),Z1637,Z1637⟩,⟨Z2404,Z7574,Z2404,Z2404⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z798,Z5515,Z798,Z798⟩,⟨(R (R Z1815 u67 67) u107 107),Z6700,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2547 121),(R Z7759 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5786 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z7158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2761⟩,⟨⟨(R u76 Z467 76),Z5013,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1471 u30 30),Z6192,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u76 Z2281 76),(R Z7446 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u121 Z3046 121)⟩,⟨⟨Z689,(R (R Z5339 u26 26) u90 90),Z689,Z689⟩,⟨(R u1 Z1663 1),Z6472,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u107 107),Z7619,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3261⟩,⟨⟨(R u65 Z849 65),(R (R Z5569 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,Z6896,Z1847,Z1847⟩,⟨Z2607,Z7787,Z2607,Z2607⟩,Z3579⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3858,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1143 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2069 102),(R Z7253 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u76 Z578 76),(R (R Z5194 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1546 126),Z6260,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2318,Z7476,Z2318,Z2318⟩,Z3121⟩,⟨⟨(R u7 Z716 7),(R (R Z5377 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z6544 u28 28),Z1720,Z1720⟩,⟨Z2482,(R Z7692 u28 28),Z2482,Z2482⟩,Z3333⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R (R Z5614 u56 56) u120 120),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1871,Z6955,Z1871,Z1871⟩,⟨Z2645,Z7827,Z2645,Z2645⟩,Z3644⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5869 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2151,Z7299,Z2151,Z2151⟩,(R Z2874 u120 120)⟩,⟨⟨Z609,Z5231,Z609,Z609⟩,⟨Z1589,Z6335,Z1589,Z1589⟩,⟨(R u62 Z2360 62),(R Z7522 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3197 126)⟩,⟨⟨Z754,(R (R Z5403 u26 26) u90 90),Z754,Z754⟩,⟨(R u102 Z1755 102),Z6600,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2504,(R Z7738 u28 28),Z2504,Z2504⟩,Z3412⟩,⟨⟨Z1032,(R (R Z5647 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u102 Z1954 102),Z7036,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2669,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z1079,(R (R Z5765 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z7123,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2720⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1352 27),Z6100,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u43 Z2243 43),Z7408,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u121 Z2960 121)⟩,⟨⟨Z652,(R (R Z5307 u56 56) u120 120),Z652,Z652⟩,⟨Z1641,Z6424,Z1641,Z1641⟩,⟨(R u43 Z2413 43),(R Z7588 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3242⟩,⟨⟨(R u76 Z802 76),Z5519,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1819,Z6884,Z1819,Z1819⟩,⟨Z2556,(R Z7763 u28 28),Z2556,Z2556⟩,Z3519⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3803,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1123,(R (R Z5820 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z7166,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2769⟩,⟨⟨(R u76 Z479 76),Z5029,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1487,Z6212,Z1487,Z1487⟩,⟨Z2285,(R Z7451 u28 28),Z2285,Z2285⟩,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z695,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),Z695,Z695⟩,⟨(R u65 Z1689 65),Z6492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z7629,Z2454,Z2454⟩,(R u126 Z3294 126)⟩,⟨⟨(R u65 Z856 65),(R (R Z5574 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1852,Z6900,Z1852,Z1852⟩,⟨Z2612,Z7798,Z2612,Z2612⟩,Z3596⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3862,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),Z5846,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z7258,Z2083,Z2083⟩,Z2840⟩,⟨⟨(R u76 Z584 76),(R (R Z5200 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1555,Z6284,Z1555,Z1555⟩,⟨Z2332,Z7484,Z2332,Z2332⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z723 7),(R (R Z5381 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),(R Z6555 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2488,(R Z7696 u28 28),Z2488,Z2488⟩,Z3372⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5626,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1894 u5 5) u38 38),Z6969,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨Z2649,Z7831,Z2649,Z2649⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),Z3884,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u20 Z1199 20),Z5906,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2164,(R Z7322 u28 28),Z2164,Z2164⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z621 u5 5),(R (R Z5244 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1601 u91 91),Z6352,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 Z2380 126),(R Z7527 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3201 126)⟩,⟨⟨Z778,(R (R Z5407 u26 26) u90 90),Z778,Z778⟩,⟨Z1762,Z6648,Z1762,Z1762⟩,⟨(R u57 Z2509 57),(R Z7742 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3441⟩,⟨⟨(R Z1049 u5 5),Z5652,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u102 Z1960 102),(R Z7058 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u20 Z2676 20),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,(R (R Z5684 u56 56) u120 120),Z1058,Z1058⟩,⟨(R u102 Z1969 102),Z7074,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2687 u56 56)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4929,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6032,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2186,(R Z7354 u28 28),Z2186,Z2186⟩,(R u121 Z2949 121)⟩,⟨⟨Z631,Z5285,Z631,Z631⟩,⟨Z1606,Z6380,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z7557,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z785 76),(R (R Z5414 u26 26) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u43 Z1782 43),Z6672,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u57 Z2521 57),(R Z7749 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5773,Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z7135 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2732⟩,⟨⟨(R u65 Z430 65),(R (R Z4976 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),Z6160,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u43 Z2250 43),Z7421,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z675 u30 30),(R (R Z5327 u26 26) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1653,Z6440,Z1653,Z1653⟩,⟨Z2431,(R Z7593 u28 28),Z2431,Z2431⟩,Z3254⟩,⟨⟨(R u1 Z814 1),Z5559,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,Z6889,Z1826,Z1826⟩,⟨Z2581,(R Z7768 u28 28),Z2581,Z2581⟩,Z3528⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3825,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1128,Z5828,Z1128,Z1128⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7217 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z5040,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,⟨Z1498,Z6232,Z1498,Z1498⟩,⟨Z2295,Z7463,Z2295,Z2295⟩,Z3106⟩,⟨⟨Z703,(R (R Z5359 u26 26) u90 90),Z703,Z703⟩,⟨(R u65 Z1700 65),Z6508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z7648 u28 28),Z2463,Z2463⟩,Z3317⟩,⟨⟨(R u20 Z880 20),Z5582,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1858,Z6925,Z1858,Z1858⟩,⟨Z2632,Z7810,Z2632,Z2632⟩,Z3619⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5854 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z7276,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2864⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1568,Z6304,Z1568,Z1568⟩,⟨Z2344,Z7497,Z2344,Z2344⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z740 71),(R (R Z5395 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1743 102),(R Z6568 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2497,Z7727,Z2497,Z2497⟩,Z3380⟩,⟨⟨(R u20 Z974 20),Z5636,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1902 102),(R Z6999 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2661,Z7845,Z2661,Z2661⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u69 69),(R (R Z5695 u56 56) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u102 Z1974 102),Z7079,(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z2706⟩,⟨⟨(R u71 Z370 71),(R (R Z4939 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z6052,Z1235,Z1235⟩,⟨(R u43 Z2196 43),Z7388,(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R u121 Z2953 121)⟩,⟨⟨Z641,Z5291,Z641,Z641⟩,⟨(R (R Z1630 u30 30) u64 64),Z6400,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2401,Z7563,Z2401,Z2401⟩,(R u126 Z3210 126)⟩,⟨⟨(R u76 Z795 76),Z5511,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,Z6688,Z1797,Z1797⟩,⟨(R u121 Z2541 121),(R Z7753 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,(R (R Z5780 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z7150,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2744⟩,⟨⟨Z447,(R (R Z4988 u56 56) u120 120),Z447,Z447⟩,⟨Z1461,Z6180,Z1461,Z1461⟩,⟨(R Z2268 u12 12),Z7440,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z681,(R (R Z5335 u26 26) u90 90),Z681,Z681⟩,⟨Z1657,(R Z6456 u28 28),Z1657,Z1657⟩,⟨Z2443,Z7601,Z2443,Z2443⟩,Z3258⟩,⟨⟨(R u65 Z843 65),Z5565,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z6893,Z1835,Z1835⟩,⟨Z2589,Z7777,Z2589,Z2589⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3837,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u7 Z1137 7),Z5833,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2058 102),(R Z7248 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5050,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1536 126),Z6248,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z7470,Z2310,Z2310⟩,Z3118⟩,⟨⟨(R u7 Z710 7),(R (R Z5374 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6524,Z1706,Z1706⟩,⟨(R Z2477 u64 64),(R Z7688 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3321⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5597,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u68 Z1863 68),Z6939,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2640,Z7816,Z2640,Z2640⟩,Z3637⟩⟩,⟨⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5865,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),Z7289,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z2869⟩,⟨⟨(R u76 Z595 76),Z5225,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1582,Z6328,Z1582,Z1582⟩,⟨(R u62 Z2351 62),Z7514,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z748 71),(R (R Z5399 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1750 102),Z6588,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2501,(R Z7734 u28 28),Z2501,Z2501⟩,Z3386⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z5643,(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u102 Z1951 102),Z7020,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2665,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u69 69),(R (R Z5705 u56 56) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1981 7),Z7100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z4945 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6080,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u43 Z2210 43) u59 59),Z7405,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z649 u69 69),Z5302,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1638,(R Z6410 u28 28),Z1638,Z1638⟩,⟨Z2405,(R Z7578 u28 28),Z2405,Z2405⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z799,Z5516,Z799,Z799⟩,⟨(R (R Z1816 u67 67) u107 107),Z6704,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u121 Z2548 121),(R Z7760 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5787 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z7163,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2764⟩,⟨⟨(R u76 Z470 76),Z5014,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1473,(R Z6196 u28 28),Z1473,Z1473⟩,⟨Z2282,(R Z7448 u28 28),Z2282,Z2282⟩,(R u121 Z3055 121)⟩,⟨⟨Z690,(R (R Z5344 u26 26) u90 90),Z690,Z690⟩,⟨(R u1 Z1666 1),Z6476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z7623,Z2451,Z2451⟩,Z3263⟩,⟨⟨(R u65 Z851 65),Z5570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),Z6897,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2608,Z7788,Z2608,Z2608⟩,Z3589⟩⟩,⟨⟨⟨(R u102 Z291 102),Z3859,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1145 7),Z5837,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2071 102),(R Z7254 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2825⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5195 u26 26) u90 90),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1547 u90 90),Z6268,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2320,Z7479,Z2320,Z2320⟩,Z3123⟩,⟨⟨(R u7 Z719 7),(R (R Z5378 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z6548 u28 28),Z1726,Z1726⟩,⟨Z2484,(R Z7693 u28 28),Z2484,Z2484⟩,Z3337⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z5615,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1885,(R Z6961 u28 28),Z1885,Z1885⟩,⟨Z2646,Z7828,Z2646,Z2646⟩,Z3645⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),(R (R Z5870 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2157,Z7300,Z2157,Z2157⟩,(R Z2875 u120 120)⟩,⟨⟨Z615,(R (R Z5232 u56 56) u120 120),Z615,Z615⟩,⟨Z1594,Z6336,Z1594,Z1594⟩,⟨(R u62 Z2364 62),(R Z7523 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3198 126)⟩,⟨⟨Z758,(R (R Z5404 u26 26) u90 90),Z758,Z758⟩,⟨(R u102 Z1756 102),Z6632,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2505,(R Z7739 u28 28),Z2505,Z2505⟩,Z3413⟩,⟨⟨Z1038,Z5649,Z1038,Z1038⟩,⟨(R u102 Z1956 102),Z7048,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u20 Z2670 20),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z5767,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z7124,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2722⟩,⟨⟨(R u65 Z422 65),(R (R Z4951 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1353 27),Z6108,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u43 Z2244 43),(R Z7413 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u121 Z2961 121)⟩,⟨⟨Z653,Z5308,Z653,Z653⟩,⟨Z1643,Z6428,Z1643,Z1643⟩,⟨(R u43 Z2420 43),(R Z7589 u28 28),(R u43 Z2420 43),(R u43 Z2420 43)⟩,Z3243⟩,⟨⟨(R u76 Z803 76),Z5520,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1820,Z6885,Z1820,Z1820⟩,⟨Z2560,(R Z7764 u28 28),Z2560,Z2560⟩,Z3521⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3805,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1124,Z5821,Z1124,Z1124⟩,⟨Z2024,Z7171,Z2024,Z2024⟩,Z2770⟩,⟨⟨(R u76 Z481 76),Z5031,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1490,Z6216,Z1490,Z1490⟩,⟨(R u76 Z2286 76),Z7456,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z699,(R (R Z5350 u26 26) u90 90),Z699,Z699⟩,⟨(R u65 Z1692 65),(R Z6494 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,Z7630,Z2455,Z2455⟩,(R u126 Z3302 126)⟩,⟨⟨Z859,Z5576,Z859,Z859⟩,⟨(R u68 Z1853 68),Z6912,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,Z7799,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3863,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5847 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7261,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u76 Z585 76),(R (R Z5201 u26 26) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1557,Z6288,Z1557,Z1557⟩,⟨Z2334,Z7486,Z2334,Z2334⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z725 7),(R (R Z5390 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),(R Z6556 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2489,Z7701,Z2489,Z2489⟩,Z3373⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5629 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1895 u5 5) u38 38),(R Z6972 u28 28),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨Z2651,Z7832,Z2651,Z2651⟩,Z3663⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3885,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),(R Z5914 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,Z7324,Z2171,Z2171⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z623 u5 5),Z5246,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1602 u91 91),Z6356,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7528 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,Z6652,Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R Z7743 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3443⟩,⟨⟨Z1051,Z5665,Z1051,Z1051⟩,⟨(R u102 Z1962 102),Z7060,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2680,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1060,(R (R Z5690 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u102 Z1971 102),Z7075,(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2694⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4930,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6040,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2187,(R Z7357 u28 28),Z2187,Z2187⟩,(R u121 Z2950 121)⟩,⟨⟨Z632,Z5286,Z632,Z632⟩,⟨Z1614,Z6384,Z1614,Z1614⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7558,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,(R u126 Z3207 126)⟩,⟨⟨Z788,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),Z788,Z788⟩,⟨(R Z1788 u3 3),Z6674,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z2522 57),(R Z7750 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R Z5776 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z7136 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2735⟩,⟨⟨(R u65 Z431 65),Z4978,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6168,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2253,(R Z7434 u28 28),Z2253,Z2253⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z676 u30 30),(R (R Z5330 u26 26) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1654,Z6444,Z1654,Z1654⟩,⟨Z2435,(R Z7594 u28 28),Z2435,Z2435⟩,Z3255⟩,⟨⟨(R u1 Z817 1),Z5561,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6890,Z1829,Z1829⟩,⟨Z2582,Z7769,Z2582,Z2582⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3830,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1129,(R (R Z5829 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z7220,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R (R Z5044 u56 56) u120 120),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨Z1499,Z6236,Z1499,Z1499⟩,⟨Z2299,Z7464,Z2299,Z2299⟩,Z3114⟩,⟨⟨Z704,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),Z704,Z704⟩,⟨(R u65 Z1701 65),Z6512,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2467,(R Z7650 u28 28),Z2467,Z2467⟩,Z3318⟩,⟨⟨Z897,Z5583,Z897,Z897⟩,⟨(R u68 Z1859 68),Z6928,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2634 u59 59),Z7812,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5857 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z7277,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2865⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z5206 u26 26) u90 90),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u27 Z1571 27),Z6308,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2345,(R Z7502 u28 28),Z2345,Z2345⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z742 71),(R (R Z5396 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1744 102),Z6576,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2498,Z7728,Z2498,Z2498⟩,Z3382⟩,⟨⟨(R u20 Z977 20),Z5637,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1903 102),(R Z7000 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2662,Z7846,Z2662,Z2662⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u69 69),Z5696,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u102 Z1975 102),Z7090,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2713 u120 120)⟩,⟨⟨Z387,(R (R Z4940 u26 26) u90 90),Z387,Z387⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6056,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u43 Z2198 43),Z7392,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u121 Z2954 121)⟩,⟨⟨Z644,(R (R Z5295 u56 56) u120 120),Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6404,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2402 43),Z7564,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3211⟩,⟨⟨(R u76 Z796 76),Z5513,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6690,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u121 Z2542 121),(R Z7755 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5783 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u71 Z2013 71),Z7153,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2757⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4990,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1469 u30 30),Z6184,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2279,Z7442,Z2279,Z2279⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z683,(R (R Z5336 u26 26) u90 90),Z683,Z683⟩,⟨Z1658,Z6460,Z1658,Z1658⟩,⟨(R Z2448 u107 107),Z7614,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3259⟩,⟨⟨(R u65 Z845 65),Z5566,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,Z6894,Z1845,Z1845⟩,⟨Z2598,Z7778,Z2598,Z2598⟩,Z3575⟩⟩,⟨⟨⟨Z287,Z3840,Z287,Z287⟩,⟨(R u7 Z1139 7),Z5834,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z7250 u28 28),Z2061,Z2061⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u76 Z575 76),(R (R Z5051 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1541 126),Z6252,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,Z7472,Z2313,Z2313⟩,Z3119⟩,⟨⟨(R u7 Z713 7),(R (R Z5375 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,⟨(R Z2478 u64 64),(R Z7689 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3323⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5610,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1864 68),Z6942,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2642,Z7823,Z2642,Z2642⟩,Z3641⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z7293,Z2136,Z2136⟩,(R Z2872 u120 120)⟩,⟨⟨Z599,Z5227,Z599,Z599⟩,⟨Z1583,Z6332,Z1583,Z1583⟩,⟨(R u62 Z2354 62),Z7518,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1751 102),Z6592,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2502,(R Z7736 u28 28),Z2502,Z2502⟩,Z3388⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z5644 u56 56) u120 120),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u102 Z1952 102),Z7027,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2666,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5706 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z7102,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z4946 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z6084,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u43 Z2212 43) u59 59),Z7406,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z650 u69 69),(R (R Z5304 u56 56) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1639,(R Z6412 u28 28),Z1639,Z1639⟩,⟨(R u43 Z2407 43),Z7579,(R u43 Z2407 43),(R u43 Z2407 43)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z800,Z5517,Z800,Z800⟩,⟨(R (R Z1817 u67 67) u107 107),Z6708,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2550 121),(R Z7761 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,Z5817,Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z7164,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2766⟩,⟨⟨Z473,(R (R Z5018 u56 56) u120 120),Z473,Z473⟩,⟨Z1476,Z6200,Z1476,Z1476⟩,⟨(R u76 Z2283 76),(R Z7449 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨Z692,(R (R Z5345 u26 26) u90 90),Z692,Z692⟩,⟨(R u1 Z1668 1),Z6480,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2452 u107 107),Z7627,(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z853 65),Z5571,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,Z6898,Z1849,Z1849⟩,⟨Z2610,Z7791,Z2610,Z2610⟩,Z3591⟩⟩,⟨⟨⟨(R u102 Z292 102),Z3860,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1146 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z7255 u28 28),Z2074,Z2074⟩,Z2836⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z5196 u26 26) u90 90),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1553,Z6272,Z1553,Z1553⟩,⟨Z2321,Z7481,Z2321,Z2321⟩,Z3124⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1727,(R Z6552 u28 28),Z1727,Z1727⟩,⟨Z2485,(R Z7694 u28 28),Z2485,Z2485⟩,Z3339⟩,⟨⟨Z956,Z5616,Z956,Z956⟩,⟨Z1888,Z6966,Z1888,Z1888⟩,⟨Z2647,Z7829,Z2647,Z2647⟩,Z3647⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1193 20),Z5871,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2159,Z7303,Z2159,Z2159⟩,(R Z2876 u120 120)⟩,⟨⟨Z618,Z5234,Z618,Z618⟩,⟨Z1595,Z6340,Z1595,Z1595⟩,⟨(R u62 Z2367 62),(R Z7524 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 Z3199 126)⟩,⟨⟨Z773,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),Z773,Z773⟩,⟨(R u102 Z1757 102),Z6636,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2506,(R Z7740 u28 28),Z2506,Z2506⟩,Z3415⟩,⟨⟨(R Z1044 u5 5),(R (R Z5650 u56 56) u120 120),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u102 Z1957 102),Z7049,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2674,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,Z5768,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z7128 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2723⟩,⟨⟨(R u65 Z424 65),Z4966,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1358 27),Z6112,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u43 Z2245 43),Z7416,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u121 Z2962 121)⟩,⟨⟨Z654,Z5309,Z654,Z654⟩,⟨Z1649,Z6432,Z1649,Z1649⟩,⟨Z2425,(R Z7590 u28 28),Z2425,Z2425⟩,Z3244⟩,⟨⟨Z804,Z5531,Z804,Z804⟩,⟨Z1821,Z6886,Z1821,Z1821⟩,⟨Z2566,(R Z7765 u28 28),Z2566,Z2566⟩,Z3522⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3806,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1125,Z5822,Z1125,Z1125⟩,⟨Z2030,Z7198,Z2030,Z2030⟩,Z2771⟩,⟨⟨Z484,Z5032,Z484,Z484⟩,⟨Z1495,Z6220,Z1495,Z1495⟩,⟨(R u76 Z2287 76),Z7457,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨Z700,(R (R Z5351 u26 26) u90 90),Z700,Z700⟩,⟨(R u65 Z1694 65),(R Z6496 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,Z7631,Z2458,Z2458⟩,(R u126 Z3303 126)⟩,⟨⟨Z864,Z5577,Z864,Z864⟩,⟨(R u68 Z1854 68),Z6913,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2619,Z7801,Z2619,Z2619⟩,Z3614⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5850 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5202 u26 26) u90 90),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u27 Z1558 27),Z6292,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2336,Z7488,Z2336,Z2336⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z733 71),(R (R Z5391 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1738 u38 38),(R Z6560 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2490,Z7708,Z2490,Z2490⟩,Z3375⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5631,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1898 102),(R Z6982 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2656,Z7833,Z2656,Z2656⟩,Z3665⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3886,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z5930,Z1210,Z1210⟩,⟨Z2177,Z7330,Z2177,Z2177⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z625 u5 5),Z5257,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1603,Z6360,Z1603,Z1603⟩,⟨(R u126 Z2384 126),(R Z7529 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z780 u12 12),(R (R Z5411 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u43 Z1767 43),Z6656,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u57 Z2515 57),(R Z7745 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3445⟩,⟨⟨Z1053,Z5666,Z1053,Z1053⟩,⟨(R u102 Z1963 102),Z7061,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u20 Z2681 20),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1064,Z5691,Z1064,Z1064⟩,⟨(R u102 Z1972 102),Z7077,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2695⟩,⟨⟨(R u71 Z368 71),Z4936,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6044,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2188,(R Z7359 u28 28),Z2188,Z2188⟩,(R u121 Z2951 121)⟩,⟨⟨Z635,Z5288,Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6386,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z7561,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z790 76),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1792,Z6676,Z1792,Z1792⟩,⟨(R u121 Z2535 121),(R Z7751 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1107,Z5777,Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z7147,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2740⟩,⟨⟨Z436,Z4983,Z436,Z436⟩,⟨Z1447,Z6172,Z1447,Z1447⟩,⟨Z2254,Z7437,Z2254,Z2254⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z679,(R (R Z5332 u26 26) u90 90),Z679,Z679⟩,⟨Z1655,Z6448,Z1655,Z1655⟩,⟨Z2437,(R Z7595 u28 28),Z2437,Z2437⟩,Z3256⟩,⟨⟨(R u1 Z823 1),Z5562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z6891 u28 28),Z1830,Z1830⟩,⟨Z2585,Z7771,Z2585,Z2585⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z3833,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u7 Z1132 7),Z5831,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z7238 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u126 Z2803 126)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z5047,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u126 Z1530 126),Z6240,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2304,Z7465,Z2304,Z2304⟩,Z3115⟩,⟨⟨Z705,(R (R Z5361 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6516,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7678,Z2472,Z2472⟩,Z3319⟩,⟨⟨Z909,(R (R Z5585 u56 56) u120 120),Z909,Z909⟩,⟨(R u68 Z1860 68),(R Z6936 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2635 u59 59),Z7813,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5860 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z7283,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2866⟩,⟨⟨(R u76 Z591 76),(R (R Z5207 u26 26) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u27 Z1572 27),Z6316,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2346,(R Z7512 u28 28),Z2346,Z2346⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z745 71),(R (R Z5397 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z6580,Z1746,Z1746⟩,⟨Z2499,Z7729,Z2499,Z2499⟩,Z3384⟩,⟨⟨(R u20 Z983 20),(R (R Z5640 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u102 Z1905 102),Z7012,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2663,Z7849,Z2663,Z2663⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u69 69),(R (R Z5699 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u102 Z1976 102),Z7091,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z4942 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6060,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u43 Z2200 43),Z7396,(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z646 u69 69),Z5299,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1633,Z6408,Z1633,Z1633⟩,⟨Z2403,(R Z7568 u28 28),Z2403,Z2403⟩,Z3231⟩,⟨⟨(R u76 Z797 76),Z5514,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1814 u67 67),Z6694,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2544 121),(R Z7757 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5785,Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z7154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2758⟩,⟨⟨(R Z462 u12 12),Z4992,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),Z6188,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2280,(R Z7445 u28 28),Z2280,Z2280⟩,(R u121 Z3045 121)⟩,⟨⟨Z686,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),Z686,Z686⟩,⟨Z1659,Z6468,Z1659,Z1659⟩,⟨(R Z2449 u107 107),Z7615,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3260⟩,⟨⟨(R u65 Z847 65),Z5568,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z6895,Z1846,Z1846⟩,⟨Z2602,Z7779,Z2602,Z2602⟩,Z3577⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3854,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1141 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2067 102),(R Z7252 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R Z5054 u56 56) u120 120),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 Z1542 126),(R Z6256 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2316,Z7475,Z2316,Z2316⟩,Z3120⟩,⟨⟨(R u7 Z714 7),(R (R Z5376 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,(R Z6536 u28 28),Z1714,Z1714⟩,⟨(R Z2480 u64 64),(R Z7690 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3326⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5611,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1865,(R Z6949 u28 28),Z1865,Z1865⟩,⟨Z2644,Z7825,Z2644,Z2644⟩,Z3642⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R (R Z5867 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2147,(R Z7297 u28 28),Z2147,Z2147⟩,(R Z2873 u120 120)⟩,⟨⟨Z603,Z5228,Z603,Z603⟩,⟨Z1588,Z6334,Z1588,Z1588⟩,⟨(R u62 Z2358 62),Z7520,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z751 71),(R (R Z5402 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,Z6596,Z1752,Z1752⟩,⟨Z2503,(R Z7737 u28 28),Z2503,Z2503⟩,Z3390⟩,⟨⟨Z1023,Z5646,Z1023,Z1023⟩,⟨(R u102 Z1953 102),Z7031,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2668,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3757,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,Z5761,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z7103,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2719⟩,⟨⟨(R u65 Z418 65),(R (R Z4947 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6092,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2242,Z7407,Z2242,Z2242⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z651 u69 69),Z5306,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1640,Z6416,Z1640,Z1640⟩,⟨(R u43 Z2408 43),Z7584,(R u43 Z2408 43),(R u43 Z2408 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z801 76),(R (R Z5518 u56 56) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1818,Z6712,Z1818,Z1818⟩,⟨(R u121 Z2551 121),(R Z7762 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5819,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z7165,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2767⟩,⟨⟨(R u76 Z477 76),Z5019,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1484,Z6208,Z1484,Z1484⟩,⟨(R u76 Z2284 76),(R Z7450 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3071⟩,⟨⟨Z693,(R (R Z5346 u26 26) u90 90),Z693,Z693⟩,⟨(R u1 Z1672 1),Z6484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u107 107),Z7628,(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z854 65),Z5573,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),Z6899,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,Z7792,Z2611,Z2611⟩,Z3595⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3861,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u120 120),(R Z7256 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z2839⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5198 u26 26) u90 90),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u27 Z1554 27),Z6276,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2323,Z7483,Z2323,Z2323⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z722 7),(R (R Z5380 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R Z6554 u28 28),Z1732,Z1732⟩,⟨Z2486,(R Z7695 u28 28),Z2486,Z2486⟩,Z3341⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5625,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6967,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨Z2648,Z7830,Z2648,Z2648⟩,Z3649⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1196,(R (R Z5872 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2160,Z7316,Z2160,Z2160⟩,Z2877⟩,⟨⟨(R Z620 u5 5),Z5239,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1600 u91 91),Z6348,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2377 126),(R Z7526 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 Z3200 126)⟩,⟨⟨Z774,(R (R Z5406 u26 26) u90 90),Z774,Z774⟩,⟨Z1758,Z6644,Z1758,Z1758⟩,⟨Z2507,(R Z7741 u28 28),Z2507,Z2507⟩,Z3420⟩,⟨⟨(R Z1046 u5 5),(R (R Z5651 u56 56) u120 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u102 Z1959 102),Z7055,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u20 Z2675 20),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1092,(R (R Z5771 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u7 Z1993 7),(R Z7132 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2725⟩,⟨⟨(R u65 Z427 65),Z4971,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6124,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u43 Z2247 43),Z7418,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u121 Z2963 121)⟩,⟨⟨Z657,(R (R Z5310 u56 56) u120 120),Z657,Z657⟩,⟨Z1650,Z6435,Z1650,Z1650⟩,⟨Z2429,(R Z7591 u28 28),Z2429,Z2429⟩,Z3245⟩,⟨⟨Z808,(R (R Z5548 u56 56) u120 120),Z808,Z808⟩,⟨Z1823,Z6887,Z1823,Z1823⟩,⟨Z2576,(R Z7766 u28 28),Z2576,Z2576⟩,Z3524⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3823,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1126,(R (R Z5825 u56 56) u120 120),Z1126,Z1126⟩,⟨(R Z2052 u38 38),Z7200,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z2772⟩,⟨⟨(R Z491 u90 90),Z5035,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1496,Z6224,Z1496,Z1496⟩,⟨(R u76 Z2288 76),Z7458,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3102⟩,⟨⟨Z701,(R (R Z5353 u26 26) u90 90),Z701,Z701⟩,⟨(R u65 Z1695 65),Z6500,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,(R Z7633 u28 28),Z2459,Z2459⟩,(R u126 Z3306 126)⟩,⟨⟨(R u20 Z868 20),Z5580,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1856,(R Z6922 u28 28),Z1856,Z1856⟩,⟨Z2620,Z7808,Z2620,Z2620⟩,Z3615⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5851 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7268,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z2862⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5203 u26 26) u90 90),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u27 Z1560 27),Z6296,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2339,Z7490,Z2339,Z2339⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u71 Z736 71),(R (R Z5393 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1739 102),(R Z6562 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2491,Z7714,Z2491,Z2491⟩,Z3376⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5633,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u102 Z1899 102),Z6988,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2658,Z7837,Z2658,Z2658⟩,Z3666⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z4921 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,Z5942,Z1222,Z1222⟩,⟨Z2183,(R Z7343 u28 28),Z2183,Z2183⟩,(R u57 Z2947 57)⟩,⟨⟨Z628,(R (R Z5274 u56 56) u120 120),Z628,Z628⟩,⟨(R Z1604 u91 91),(R Z6364 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u126 Z2386 126),(R Z7530 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3204 126)⟩,⟨⟨Z782,(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120),Z782,Z782⟩,⟨(R u43 Z1770 43),Z6660,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u57 Z2516 57),(R Z7746 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3446⟩,⟨⟨Z1054,(R (R Z5669 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u102 Z1965 102),Z7064,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u20 Z2682 20),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31482 ok31482)
