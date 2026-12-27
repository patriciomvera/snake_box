import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s13690 : Store4 := (node (node (node (node (node (lf 155653) (lf 3288719399) (lf 14966964382) (lf 15302459464)) (node (lf 7526974222789667537028) (lf 11732412989545260630046) (lf 62129454063665) (lf 122057602613296)) (node (lf 48929945346069) (lf 57729796874311) (lf 3375457) (lf 936830093333495828)) (node (lf 11476983971) (lf 16040730831) (lf 704536) (lf 8781623050071129653290))) (node (node (lf 872488965) (lf 62125695672337) (lf 15369781412) (lf 128656551526476)) (node (lf 1695919) (lf 4765294659) (lf 3449251) (lf 8781415865796572561416)) (node (lf 120409073868947) (lf 114912455614601) (lf 3219847) (lf 101165136936982)) (node (lf 125905692565637) (lf 941365585509941392) (lf 15302098972) (lf 999906881764573252))) (node (node (lf 319495) (lf 6863008549520194945170) (lf 1108016365720617126) (lf 8456634454)) (node (lf 1543675923) (lf 125907571876035) (lf 3277079) (lf 6051207673089068548108)) (node (lf 87971467526284) (lf 129206375243971) (lf 1474695) (lf 7674638256163890004000)) (node (lf 96768164659336) (lf 118761551593620) (lf 13691682892) (lf 8781623061066245931070))) (node (node (lf 352267) (lf 1515703) (lf 69826572574827) (lf 128658296356966)) (node (lf 117108525670533) (lf 8412670172895966150788) (lf 3424567) (lf 7674737324360576057356)) (node (lf 14966841503) (lf 114912724082829) (lf 14630871130) (lf 999900283486847014)) (node (lf 8633913990596238000266) (lf 190221820584010) (lf 128655075131446) (lf 999917871512141912)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 1585320401457250336) (lf 1053952271484534856)) (node (lf 1187979) (lf 12819292335) (lf 2023635) (lf 114362497499206)) (node (lf 18143619751945) (lf 57729259986953) (lf 3309929) (lf 8781370837496880168982)) (node (lf 15235113123) (lf 14966972615) (lf 15301607448) (lf 7305766433879904206896))) (node (node (lf 9463472261) (lf 1450157) (lf 1892455) (lf 1736790)) (node (lf 2214731785) (lf 14161584323) (lf 3227913) (lf 101164197412872)) (node (lf 8043618172539877081226) (lf 972891882211819716) (lf 3408255) (lf 7453367393773962166294)) (node (lf 10847144907794593103878) (lf 14698586323) (lf 100067101294636) (lf 999910180299456586))) (node (node (lf 1368199) (lf 99517749035156) (lf 61030076604459) (lf 15302606938)) (node (lf 12013707411) (lf 117111747322053) (lf 3391773) (lf 7231799293808627335180)) (node (lf 4228112411) (lf 129207314800843) (lf 102263910301754) (lf 101165808025632)) (node (lf 1400875) (lf 1540282755513507862) (lf 1474656) (lf 891820485338775620))) (node (node (lf 1400971) (lf 172627486793770) (lf 69826438324327) (lf 15704506474)) (node (lf 954848892909928580) (lf 127007083520195) (lf 3178821) (lf 972854492306014220)) (node (lf 53328528777233) (lf 936861435992506508) (lf 15704612970) (lf 972868785957175334)) (node (lf 26941055131661) (lf 122060489244826) (lf 12483280954) (lf 26941055131661)))) (node (node (node (lf 1335431) (lf 11745452199) (lf 15369789603) (lf 109959619412040)) (node (lf 1695889) (lf 1564857) (lf 1728691) (lf 118761215164496)) (node (lf 50031738724379) (lf 48933166948361) (lf 3342703) (lf 6494019608349008805910)) (node (lf 125906229436579) (lf 53331750395977) (lf 1867800) (lf 7969930285327948841008))) (node (node (lf 11074117765) (lf 12550840499) (lf 135805726941383) (lf 119854284357718)) (node (lf 9731940489) (lf 15235342531) (lf 3293453) (lf 7674737322161552801800)) (node (lf 18143888187405) (lf 972891882211819656) (lf 9060483083) (lf 7674755344256643710998)) (node (lf 15503646887) (lf 14698569875) (lf 119858310889516) (lf 1071975470918910040))) (node (node (lf 9740205138888510980100) (lf 105015777091735) (lf 129207851638955) (lf 1867872)) (node (lf 12013756563) (lf 125907571875973) (lf 3326247) (lf 7969732107153134878732)) (node (lf 10805829783) (lf 8634058124478226456714) (lf 109960223178824) (lf 7969759141945038684196)) (node (lf 102816082665643) (lf 48934106505241) (lf 1474672) (lf 7969930297422576746566))) (node (node (lf 80999653353768227677749252) (lf 105015911211163) (lf 131407344877774) (lf 114358605185036)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 3227975) (lf 828744804740546580)) (node (lf 10805813393) (lf 5436465227) (lf 1474584) (lf 909828291207708714)) (node (lf 97318390292621) (lf 1826911) (lf 981894675970048072) (lf 97318390292621)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 15772442819) (lf 981896875395989580)) (node (lf 1302663) (lf 1515697) (lf 210015244632158) (lf 828743704423596040)) (node (lf 102814874558611) (lf 57729796874249) (lf 3482023) (lf 891813891356016662)) (node (lf 12148056197) (lf 114912858317001) (lf 94568469331996) (lf 8781650074967428808752))) (node (node (lf 13221798021) (lf 12282388643) (lf 1108016365720846534) (lf 1867862)) (node (lf 10805715081) (lf 11953832472922519257092) (lf 3293455) (lf 936823496263729160)) (node (lf 88521223348365) (lf 99740291233317385788735498) (lf 1105944) (lf 891797395594592282)) (node (lf 11879637129) (lf 118761551708356) (lf 11543756844) (lf 7969885257028256448574))) (node (node (lf 13490069641) (lf 9076626847213796245654) (lf 129207784521898) (lf 15436906598)) (node (lf 99516339626131) (lf 125908377182341) (lf 3309867) (lf 7969786150348663422988)) (node (lf 12819095707) (lf 44535388921869) (lf 13691347020) (lf 972878685588357156)) (node (lf 129205167022243) (lf 14564360392) (lf 116560447389750) (lf 8191327257303536304202))) (node (node (lf 95118293049477) (lf 104466155389082) (lf 1076488969238724782) (lf 114359544709146)) (node (lf 100066162565254) (lf 48933166964805) (lf 3391835) (lf 7305793440084505690132)) (node (lf 2886000675) (lf 7449731143) (lf 128657088397336) (lf 7453376411968333201450)) (node (lf 96768634470540) (lf 69825364451415) (lf 981894676372734024) (lf 96768634470540))))) (node (node (node (node (lf 286725) (lf 4228259887) (lf 53332689952801) (lf 8634112164368642523208)) (node (lf 7527046280383705464964) (lf 12819325111) (lf 1657386792662138960) (lf 15973417070)) (node (lf 18143619768329) (lf 44535120453641) (lf 3408225) (lf 8781343815899115896854)) (node (lf 12013854883) (lf 13893198023) (lf 8456421400) (lf 8781650071668893925418))) (node (node (lf 1409359877) (lf 1369121227842879504) (lf 125909249589412) (lf 13691125836)) (node (lf 7600842271574581133446) (lf 5033746499) (lf 3482023) (lf 936849886690279432)) (node (lf 6862900449933387776138) (lf 119310502125705) (lf 3416479) (lf 1071957876451164182)) (node (lf 125906229436549) (lf 114912791199888) (lf 10469900316) (lf 936857586492899398))) (node (node (lf 581639) (lf 99517816152213) (lf 62129454243913) (lf 1032278)) (node (lf 1812127763) (lf 117111747289283) (lf 3293463) (lf 6272568601973985820684)) (node (lf 2214846491) (lf 129207314784459) (lf 1474699) (lf 8781442900588476366880)) (node (lf 101166211170440) (lf 52232775720983) (lf 1736884) (lf 7674737355146901635140))) (node (node (lf 614411) (lf 1515701) (lf 69826572574823) (lf 15435956326)) (node (lf 117110136348821) (lf 8412670172896167501956) (lf 3391803) (lf 891789699013197836)) (node (lf 1318945) (lf 112713566560397) (lf 1106016) (lf 7674737338654227218470)) (node (lf 8633913991695749628042) (lf 190221820583962) (lf 12214730806) (lf 8781650096957661364312)))) (node (node (node (lf 1335429) (lf 11879702699) (lf 15504023779) (lf 128656283091016)) (node (lf 1187975) (lf 12819292319) (lf 2023603) (lf 122059079008326)) (node (lf 48929945329673) (lf 48933703852101) (lf 3391851) (lf 6272631657866327261206)) (node (lf 11611185315) (lf 16040714439) (lf 786456) (lf 7969849220534656024624))) (node (node (lf 10000343173) (lf 11879686289) (lf 61029808136231) (lf 1736800)) (node (lf 3288473609) (lf 15235326147) (lf 3293449) (lf 7305793433487435923464)) (node (lf 1286173) (lf 7969930299079227113608) (lf 3441023) (lf 7674728322658879438870)) (node (lf 12282290339) (lf 14295916739) (lf 102266124582956) (lf 972891881070067792))) (node (node (lf 1630343) (lf 101167217803412) (lf 199018987479114) (lf 14630649946)) (node (lf 14161191059) (lf 125907840344261) (lf 3244321) (lf 7453160222693544607756)) (node (lf 6375596059) (lf 129207314768067) (lf 1053944576715079738) (lf 8781587015776552484896)) (node (lf 58827831877675) (lf 1777753) (lf 1867956) (lf 7969930296323065118788))) (node (node (lf 1663115) (lf 172627486793754) (lf 110620845065368920025317422) (lf 1032304)) (node (lf 954862087519248530) (lf 127007486189767) (lf 3195205) (lf 8781623033578455236620)) (node (lf 10625473221738958618640) (lf 114362968260748) (lf 1106032) (lf 7305703380186586021930)) (node (lf 24741897609229) (lf 122060489179290) (lf 112163608428616) (lf 24741897609229)))) (node (node (node (lf 1597575) (lf 12819226795) (lf 15772475619) (lf 1035944476218802252)) (node (lf 1302667) (lf 1564849) (lf 135255098540210) (lf 122059750096976)) (node (lf 85231410240267290920763402) (lf 57729259970569) (lf 3375473) (lf 8781415873493153955862)) (node (lf 12148121765) (lf 62127843418185) (lf 15704342552) (lf 8191327243009885143088))) (node (node (lf 13221601413) (lf 12148170915) (lf 135805726941351) (lf 14630469718)) (node (lf 10805715085) (lf 14161633475) (lf 3162383) (lf 7969885227341442498568)) (node (lf 1279039888305635348) (lf 972891882211803272) (lf 109960223064088) (lf 7969930271034297679894)) (node (lf 8486322024707295297670) (lf 981901281160872082) (lf 11543511084) (lf 1071978769453793374))) (node (node (lf 9740205143287027277830) (lf 7010591510958326464662) (lf 130857656139978) (lf 917600)) (node (lf 14161240211) (lf 125908377247941) (lf 3162411) (lf 738667311682322444)) (node (lf 12819112095) (lf 8634058124478159274122) (lf 109960223260744) (lf 765702103586127908)) (node (lf 129204227498147) (lf 53332287234073) (lf 1474686) (lf 936857581124190278))) (node (node (lf 95118293082253) (lf 102816351084699) (lf 131407344877742) (lf 122055186694156)) (node (lf 84022336846697872777953286) (lf 1035941177349128326) (lf 3195211) (lf 828750302298767380)) (node (lf 88521290514576) (lf 5436465223) (lf 12214255640) (lf 972878685991010346)) (node (lf 97318390243469) (lf 53332690034775) (lf 109957605933128) (lf 97318390243469)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 15772442787) (lf 13690994764)) (node (lf 1695879) (lf 1515681) (lf 210015244632126) (lf 7674512142180183867400)) (node (lf 120407060603027) (lf 57730333745161) (lf 3252619) (lf 936849887629803542)) (node (lf 15369412773) (lf 114912724066449) (lf 12080873500) (lf 972881985465417790))) (node (node (lf 1105927) (lf 12282388627) (lf 1108016365720846502) (lf 126452293746774)) (node (lf 14026940553) (lf 11953832472922519257092) (lf 3326223) (lf 8191327221019652587528)) (node (lf 87971467575444) (lf 120410416455883) (lf 10470088732) (lf 8191327230915257237530)) (node (lf 11879620745) (lf 118761551708308) (lf 12215287862) (lf 8191246185913173721150))) (node (node (lf 900799099506311300) (lf 9076653869361651826838) (lf 1071985919098699946) (lf 15705342058)) (node (lf 117108525670547) (lf 8412670172896167502018) (lf 3178801) (lf 792710507210866700)) (node (lf 14966579355) (lf 42336231399437) (lf 1736843) (lf 7674737337554715590692)) (node (lf 6862972516324592599178) (lf 1777864) (lf 12214599734) (lf 8191327260602071187536))) (node (node (lf 112710479093893) (lf 102816283967642) (lf 62129856913489) (lf 108862389141536)) (node (lf 819742003734659206) (lf 57729259987013) (lf 3440987) (lf 7674737328758622568468)) (node (lf 11476967587) (lf 14027448523) (lf 1736728) (lf 7674737340853250474026)) (node (lf 95119165653132) (lf 14967062734) (lf 981894678385999944) (lf 95119165653132))))) (node (node (node (node (lf 286739) (lf 7449485359) (lf 1585320401457315920) (lf 1035937872975020104)) (node (lf 7527046286980775231620) (lf 12819325103) (lf 1657386792661942320) (lf 114361960628286)) (node (lf 48930482233367) (lf 57730333745223) (lf 3490145) (lf 828750302432985110)) (node (lf 15235080355) (lf 14966972619) (lf 119853210615832) (lf 972878686393663536))) (node (node (lf 2483101701) (lf 11879702701) (lf 125909249589412) (lf 13691240524)) (node (lf 1140957193) (lf 13356277955) (lf 3178761) (lf 972878683709308936)) (node (lf 8043492070650799079562) (lf 119310502109321) (lf 3359103) (lf 7969849206241004863510)) (node (lf 8412526040113556504708) (lf 114912791167120) (lf 10470015004) (lf 999907981276201030))) (node (node (lf 1122439) (lf 101167217918116) (lf 197919140266056) (lf 119854284406874)) (node (lf 10134659219) (lf 125907840311491) (lf 3277083) (lf 6493929530858903093260)) (node (lf 2214846487) (lf 120410416439491) (lf 12214919222) (lf 972878685319921696)) (node (lf 101166882275464) (lf 48934106488855) (lf 1474646) (lf 7969885260326791331908))) (node (node (lf 1155211) (lf 1531963) (lf 69826572574799) (lf 15436071014)) (node (lf 117110136283269) (lf 98531217785703672605851654) (lf 3309887) (lf 7969903243938975268876)) (node (lf 53328528793629) (lf 114912724033677) (lf 1867911) (lf 891803992664358950)) (node (lf 1417261) (lf 122610245001371) (lf 15302344762) (lf 1071975465952804952)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 15772459235) (lf 1053952272424058952)) (node (lf 1302673) (lf 860289795624386718) (lf 1859795) (lf 114362765934666)) (node (lf 48930482233353) (lf 57729796874309) (lf 3457387) (lf 6493992586751244533782)) (node (lf 12148056227) (lf 16040845519) (lf 8456503320) (lf 7674737344151785357360))) (node (node (lf 11074084997) (lf 1450129) (lf 131407143526599) (lf 1867988)) (node (lf 5435957257) (lf 13624729795) (lf 3195149) (lf 7674728314962298044424)) (node (lf 18143888236565) (lf 936859236700815496) (lf 3473791) (lf 7674737329858134196246)) (node (lf 12282355879) (lf 14295916691) (lf 112161729380396) (lf 999917876880851032))) (node (node (lf 9739988966106397196292) (lf 34638307581975) (lf 199018987479082) (lf 119855224062042)) (node (lf 10403111059) (lf 125908377215173) (lf 3211559) (lf 7674521151578461880332)) (node (lf 4228112407) (lf 8043708269824413548682) (lf 102263910432826) (lf 8191327234213792120864)) (node (lf 90067113590792198824411146) (lf 53332287348809) (lf 15436513382) (lf 972885278631592004))) (node (node (lf 1155085) (lf 105015911276715) (lf 131407411994831) (lf 122054918258696)) (node (lf 954862087049461892) (lf 927851487757353094) (lf 3162439) (lf 999876090070286348)) (node (lf 87046200935750735069642768) (lf 112713499443340) (lf 125354794778648) (lf 7969786166841337839658)) (node (lf 26941055082509) (lf 120410617757850) (lf 1053958874459881544) (lf 26941055082509)))) (node (node (node (lf 1335435) (lf 16040452267) (lf 15504007363) (lf 14228750412)) (node (lf 1433739) (lf 1564833) (lf 16577781943) (lf 130855843250256)) (node (lf 102815008792731) (lf 57730333810761) (lf 3441009) (lf 8781442895090918227990)) (node (lf 11611185285) (lf 62128917192781) (lf 917528) (lf 972874283515314224))) (node (node (lf 11074183301) (lf 12148170899) (lf 131407143297191) (lf 7516979286)) (node (lf 11879456909) (lf 15235375299) (lf 3244303) (lf 891787499989942280)) (node (lf 88521223397525) (lf 1663051) (lf 9060401176) (lf 999900282681540634)) (node (lf 11879637157) (lf 119311307530389) (lf 15302230060) (lf 7453376422963449479230))) (node (node (lf 9731907717) (lf 9076653869361651925158) (lf 130857656139946) (lf 8456634464)) (node (lf 1220629) (lf 117111747289221) (lf 3195179) (lf 7969759128750899150860)) (node (lf 14966595743) (lf 1679437) (lf 13422878792) (lf 7969786163542802956324)) (node (lf 129205167038635) (lf 14564360392) (lf 109963377180726) (lf 8191327255104513048646))) (node (node (lf 112710479126669) (lf 104466155454634) (lf 131407344681134) (lf 114359142055956)) (node (lf 86871553228934) (lf 1646665) (lf 3342667) (lf 936849887495585812)) (node (lf 2617548835) (lf 6376005711) (lf 13422362648) (lf 1071957877793341482)) (node (lf 96768634470564) (lf 69825498701915) (lf 13422477384) (lf 96768634470564)))) (node (node (node (lf 1597603) (lf 8781505959783715651750) (lf 8634112179769926238370) (lf 112158642536524)) (node (lf 1433759) (lf 1450145) (lf 210015244501054) (lf 828744803935240200)) (node (lf 120409073885339) (lf 119310502125765) (lf 3449251) (lf 972878684648833046)) (node (lf 15369281669) (lf 114912791199944) (lf 109961632350236) (lf 999903583229689918))) (node (node (lf 73735) (lf 12550824099) (lf 1071983720075411622) (lf 15704342614)) (node (lf 14027071633) (lf 112713432342723) (lf 3195157) (lf 972852293282758664)) (node (lf 87971467575436) (lf 129206509478091) (lf 11543830572) (lf 999883786651680794)) (node (lf 828759099600830600) (lf 972894631594852500) (lf 12483723322) (lf 891817186803892286))) (node (node (lf 106507) (lf 12416639157) (lf 1957999) (lf 1867888)) (node (lf 117110136283283) (lf 7822338331541218279556) (lf 3211569) (lf 999900281742016524)) (node (lf 12819095703) (lf 44535388872717) (lf 9060483158) (lf 891802893152731172)) (node (lf 8633859947400709554314) (lf 14564360392) (lf 125356540297270) (lf 972891875701358672))) (node (node (lf 112711552966797) (lf 1564735) (lf 62129856913457) (lf 114359947362336)) (node (lf 18143619768341) (lf 40136939708425) (lf 3473755) (lf 7969885233938512265236)) (node (lf 12013838499) (lf 14027448519) (lf 119852807929880) (lf 891806191687614506)) (node (lf 96768634421388) (lf 14967062686) (lf 13422559304) (lf 96768634421388))))) (node (node (node (node (lf 1106053) (lf 3154468903) (lf 1585320401457315872) (lf 1035937873914544200)) (node (lf 81605370723245044590002182) (lf 12819325087) (lf 2023651) (lf 122058944790596)) (node (lf 48929945346057) (lf 48933166964745) (lf 3514795) (lf 8191075027137100775446)) (node (lf 12013887651) (lf 16040714443) (lf 119855223881752) (lf 999900284157935664))) (node (node (lf 4630618117) (lf 1450159) (lf 15369535652) (lf 128657088397398)) (node (lf 3288473613) (lf 13624713411) (lf 3211529) (lf 999900281473581064)) (node (lf 8043618172539944263818) (lf 119311039013001) (lf 3383707) (lf 8781505945485701529622)) (node (lf 10846928735012479320070) (lf 114912656949392) (lf 12081004588) (lf 108864000032838))) (node (node (lf 1237127) (lf 101167217918100) (lf 1925227) (lf 14630518874)) (node (lf 10403094675) (lf 125908377182403) (lf 3293467) (lf 828744804203675660)) (node (lf 2080595991) (lf 129206509461699) (lf 981886982677020730) (lf 999900283084193824)) (node (lf 101166882259080) (lf 52232641372183) (lf 14631207002) (lf 8191246189211708604484))) (node (node (lf 1269899) (lf 34638576050203) (lf 69826572574767) (lf 15704391786)) (node (lf 810733704834072708) (lf 113812943986883) (lf 3350935) (lf 8191327223218675843084)) (node (lf 53328528777241) (lf 114362968260804) (lf 1867915) (lf 8191327237512327004198)) (node (lf 26941055131685) (lf 122060489244874) (lf 12483166266) (lf 26941055131685)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 15369789635) (lf 13422690376)) (node (lf 1433745) (lf 12819308705) (lf 1859763) (lf 122059347443786)) (node (lf 1269787) (lf 44535120437257) (lf 3285391) (lf 8781388851895389683734)) (node (lf 15369281699) (lf 1712209) (lf 15301738520) (lf 891809490222497840))) (node (node (lf 10000375941) (lf 12282405043) (lf 131407143526567) (lf 1736816)) (node (lf 3288604689) (lf 14161600707) (lf 3260685) (lf 7969876220142187741192)) (node (lf 18143888236557) (lf 972888033719779464) (lf 3506559) (lf 891795196571336726)) (node (lf 15503581351) (lf 14698569923) (lf 11543429164) (lf 118759604682840))) (node (node (lf 79791760533807327459983364) (lf 170428463505430) (lf 131407411765419) (lf 14630764634)) (node (lf 14161207443) (lf 117111478853765) (lf 3309863) (lf 8781325796003048243212)) (node (lf 10805829787) (lf 8634004080183119200394) (lf 102263910547514) (lf 999887085186564128)) (node (lf 90068884478223274941366282) (lf 53332287348761) (lf 15704948842) (lf 909835983359918150))) (node (node (lf 42334217805837) (lf 105015911276699) (lf 131407411994799) (lf 87970325725196)) (node (lf 954862087519248516) (lf 1035937878814244998) (lf 3211591) (lf 8781650055176219508748)) (node (lf 10805829789) (lf 114362968211596) (lf 11543085080) (lf 792726999885283370)) (node (lf 97318390292645) (lf 999919527894007962) (lf 14228717640) (lf 97318390292645)))) (node (node (node (lf 1597579) (lf 12819226791) (lf 15504007331) (lf 112156629188684)) (node (lf 1695883) (lf 12416589985) (lf 16577773750) (lf 130856782774366)) (node (lf 120407194837147) (lf 48933703852041) (lf 3457393) (lf 882806692101259286)) (node (lf 15369347237) (lf 62128917192777) (lf 1032216) (lf 8781623053369664536624))) (node (node (lf 13221666949) (lf 12550856883) (lf 135805189808295) (lf 786518)) (node (lf 14026940557) (lf 8338874188302428700867) (lf 3260687) (lf 7969930263337716285448)) (node (lf 86322065875085) (lf 58829979623499) (lf 9060483096) (lf 7674737332057157451802)) (node (lf 11208532105) (lf 119311307415701) (lf 128654404042796) (lf 7674737351848366751806))) (node (node (lf 13490004101) (lf 9076653869361651925142) (lf 130857655943338) (lf 1032288)) (node (lf 10182728842672787832836) (lf 125907840311429) (lf 3244331) (lf 765688909446594572)) (node (lf 10671579287) (lf 44535388921925) (lf 13691314252) (lf 792723701350400036)) (node (lf 129205167055019) (lf 1777876) (lf 14228570166) (lf 972886378143219782))) (node (node (lf 112711552868493) (lf 104466155454618) (lf 131407076245678) (lf 114359276273686)) (node (lf 100065692762246) (lf 44535120453701) (lf 3424599) (lf 972878684514615316)) (node (lf 2885984291) (lf 5302214727) (lf 13690830872) (lf 7969849217236121141290)) (node (lf 792728653582860428) (lf 69825498701911) (lf 109959619199048) (lf 792728653582860428)))) (node (node (node (lf 7158066364012550996100) (lf 1450033) (lf 15369781444) (lf 15302492236)) (node (lf 1695903) (lf 104465954111648) (lf 3318163) (lf 828750301493461000)) (node (lf 120409073901723) (lf 110514274869385) (lf 3187075) (lf 999900282413105174)) (node (lf 125906229502117) (lf 941365585509941392) (lf 10469687324) (lf 972885284000301124))) (node (node (lf 188423) (lf 12550824083) (lf 1108012517094375590) (lf 917590)) (node (lf 14027202705) (lf 117111478853827) (lf 3162391) (lf 999873891047030792)) (node (lf 86321998758028) (lf 120410282221763) (lf 11543863340) (lf 8781415878990712094752)) (node (lf 101166882275492) (lf 117112082825364) (lf 13423247432) (lf 8191327250706466537534))) (node (node (lf 221195) (lf 12416639157) (lf 62129856929895) (lf 1867902)) (node (lf 99516339626117) (lf 8412670170696942895236) (lf 3408183) (lf 7969849200743446724620)) (node (lf 14966579351) (lf 114912724082885) (lf 1106006) (lf 972878685722574886)) (node (lf 8633913991695816810634) (lf 1794139) (lf 15302311990) (lf 8781623070961850581072))) (node (node (lf 6346382602072256233604) (lf 69823216705591) (lf 62129856716849) (lf 122056528871456)) (node (lf 13745439023113) (lf 48933703852103) (lf 3318163) (lf 891794097059708948)) (node (lf 15235063971) (lf 14966989007) (lf 6443155480) (lf 8191327239711350259754)) (node (lf 3288719403) (lf 122610177917086) (lf 109959619280968) (lf 3288719403))))))
set_option maxRecDepth 524288 in
private def p13690 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9222adc3f507c1156603e81f88a970b04168801e85c30024170452b8a7e0194034852a83ef064c0fb45478326092a29fc54b0a8e152c03580690a7e156c2a685610d9a156439587710ad11cae03580690996159a366c097011201ac032836d10f20daa364c06b00ce0faa1acc3590d9a0d5c364435986b20d6c395416b828605aa3b8c1cb066e1dc243cc2c9074921de0328067027d153603580670a99153e035806707da0ea42ad454d87520fb22a5c2630a8514ae0c981fa894312842954549874a0daa2a3c097012a024c035806900ce15342a784010a4215241f584570a8e152c1fa84610f6521d60198082830f061c0c4849290e7124c0c4827a90e3100404683a2897712ec19c486f817e0e8a436c15904e2048a3cfc79f061e1eaa435c38b05e121a610581ef10cf05ec0ed4865805a016a407c8630146019c13d44b183d201c4258880e90c701a410980a2893f127c407486182f2203a42fc039003d217620a84d5892a124a03bc22b00ee07e2111c1ff04461354407485b82ae033407d485984e2149242bc4fd0a1211842254855850608dc13a420d841a0a323f6c7ed0931214e282852e90a3064c12240ef818e048a075c0ef001203aa264c4c90a05213e246841e909b0ea40c2484b87520ee2424c0b707450b8e03e81fc85b70b6c00682e2908f123c212484587520eea421c23104f521061d483be907f066c125483d85a6109241dc40d08a520e61a183e6906f140c2024835823a0fa2419c411003d20c607083be905f1044207801e905b0ea41f3482b81c60922414c19b0489209e0ea8454904b1034210482383aa09d2410c17b03b9130e0aa80bd0985207e2098452824f031c0a781350245034e091812701a60f9a279c41b09e520761bf8400885b006c06480cb05e610b42188492902b0ac415784928ff308bc12243238646016a3fbc40d083d1fbe14380a28a230584288452381d203bc06482448a4311dc23a841308b1147615582de82d70084097816a8a330e34287451184361fda265c40d08b105b6265816c8a1f086c23b450d81b2063400f44bd854a0bca0bec17d0349073e15082e4834f07a40ff8061034e000c0e742ab85560aa424940d781ae0132256c5050809096e17a83da81af129c25e80d684a7094c245825a839f07fc0e741a780ba12b2020c041034d141e0a2850e839b01840e644cd840e133218ac3170629014601e8050809b00f4026404f807a013a089c05f02250b9602182e480e30174038433980c60ce227bc51d09ed132629184c88a0b141c28245098a321432273c4e70a2113fe27f850889d71484275416b815200f40b5451380d2144a292c0690a490d36035834c810b0194042408380ca020a1a7c06b069d06ce02481b283c701a40f141db80d2076a0eec06903b9077e03481de8fd301a43f741e180d2078207dc04701f5016e022805a81030194040407f80ca01fa07ac04701e9049603381248247019c09142ef80960bba178c04b05e113d615687f889a701243f440b3827202ca0e7c4d3039d05ae0b5804c89e7106400f44ef818a03de02380f689bb02ac40a40f9808e03e2059c0b302e5135626e84d485e7012c17944d78d6a1002267c4e709e90b8600d82e0835301040d444c386fe028a25fc227014512ee277852109e50d46035835086a701ac1a940f3849a03ca24fc4a909ad021e25d8086834f127c0d44025807a0092029c03d00a50096012804c81e700f407984ff099e069c0028003097d03ce01e84ab098603ca26cc4ff09b1206e023815f01e90a060a4805f050113960bd81f885030a0408984e509fe131a0b5c4cb02d5073613381cc87c70fcc1f1480f80c2073227cc52909c7148c27144b189b213fc25841f380ca02d40f9880e89b7148c27c44d389a6136c111481987ee1272409c3810145203605888128a3f0234049880c8a37147c26944cb899612a628d84a8902b010440a4817813e0a323fdc02b0ff52056011804c901f00c403f44cd80c201040bc880f039e133429084d490270194014807e902300a4015813e896b12d404344f1810e0b9425a851b09e1203e0bc81a8896f030c25b40f3809a000407944ad80e2088c25684dd8a421372260c06b06f6028a25bc087096e1304079450f807e009405481030967013404384b30949131628784c489db147c276412780ce049a25fc0f3009a12fc28f84a4897b148425e450b8a5212e6291850a893f133c043849f097112ce28f84b2901b00bc03f4517811e0a32251c4a30a2d1ffe0cd87fe8253019c094418585920ee20c1c183030a124a405c167080d04ce088813289c308bc123424f81e2093a250c4a109c2093a404c27704f208f40ee48078032006c20e4805879e149e07883c88a4b084c0ed4513842207721d3c499090614942938512873b0e7404883a69007002400d82dc900309dc13d806902f6084c0ee47ff84c609123fec7fd0d6e0c0435947fd862a1ae418286b089b7147c26d46b58122027c0b94315862a0bfc35a42ed80960bb23fdc0450172016a260c50f098105fe118824482fb05f40bf84928ff3012c1c182ec8fef0e3405147f5818a03a23f9c20f08ed0ff60cd842687f70ff404f83fa8fe3068c0c8801e8fdf06040ed47ed8a4e14923f5c3ab075a007a3f4c181042206ca3f3c3f307c1186e1c983970c35) (ReplayFast.packedGroup 6 0x5844044747836e10f239cc2d30ad11cde246843a8e470fdc40544fb89f613dc402450789ee13ea1a9c41f05a60efc283848f08220ad43808353018e027c1bd872302491cbe1ed83b88a170fdc2854417892a105c249472d87f20fd431b472380d6154c00f82a706de04dc1df470184f609dc10981dc831f10440c784208dff13d421e46f3875200e401a83be8a171bcc285846909311bf6245848f08711bee1fb849885af109c21082d710651be624788008d37125434d403180620212159c2b303511bce234844a8dc70e1c05146e1846e0a0c13b46b98062020234dc1b1087d19ee1568383069d18260cb81f488070a9c201460786be0dec1dc83ab07520d4a302c4970925180e21e84968abb036c00f455586a60dec1b7455385aa20c229ac26104a514ce06380e68a63008c2aa451b89b620da289c39b0145143603e82108a0f004c28344b38ba212cc2e4450781360d4a238c2b506a506260c4847089f30b2c2b444dd817a0e9226cc38708e912ce2e3855b0ba508461148210894b118c24c449f88c211a4302414581e21c8a098c1310289126e3cf86a488e708a40fe414d829a1822238c17b08411106296849a885b0b5c0d0c1a10849100e0cb842487cb065c2134211832e07f20c0c1810422078a0ffc4f9093501060ff80408003080c000405d83321432001c05d00050f761bf887086370e2c21641a7814e069a0abc69b063502a60ad80a882a3054407a40cd819a055a1bac263107d0dc61188274862b08443f44297823a0faa147c3e9092209ea12dc38d042a028a104c3950809081e08e81088403123c21f41e5846209da0bac4430cb105b60a6860708be18320a6c46308c2180a098c1310ff9051609886b9062a1af2098c55d088104261d483e881e7056c07740d7882e007a060c27b051902b60c0851281530e141f283fe813310641a0845280c311c40508472809b07540fa403b806601fa012c3cf0c55008e12d802305ea14cc29a402382da012c01182f50136022c3d38319074a1e8a011c2f507ba05b40118533052e009407f828f004a012c024803b0eca1f4c3c787bd040202b40a6403b8096012418c87630f1a1edc10080ab0299009602580470049008e011804b0cf5009639683190e5d008e01d84d902da0c6401283dd0152008c026804b008e1cba01dc0250aa605b41ee804700961cb406081090152008c06b40258aa605b41ee810901520264045804b0092011c0078007025604c4096803b0ec61cb43708737028a01fc09181e504ca01840f981f10eb61dec0128175040e127a030c00f0132048c132804700961cb402487630f1a082426e80f3094a1edc28d886d10c21dea01dc16d0096011c18c872f02da0c6402580490eca0f74095816d06321be4098804b0dc60264007812502da0f740458007010201fc01d81f303e20c64187804b06e20dd41b180610eba1df4031850686eb0c6418786f286e3012c1ba837100c20d8c1f287c680c3012c3e7403b828a003c04c812306320424054804b0412100c030803b06e21f3a201c2090116001c0408099001e0494187804b06c60f943e3840306ea14c401d406180c2018c3bc827101e61ed2104c04b001e080410482070f1221b43b5403b828a04240548023007612ca37cc12d00961ce2283c2070a0d01360a2804c8aa30b4c266c84f077d05b6022804b05ea13342a8404d820605b402646f380961f222a9c2f50a6514d602580450aba154a18dc5350f8a0c6c3e44535862214d234dc2fd06120c1c3e6455d860e0c2418187dc829b053407945538ffa1af402580450ffa0bfc35c42fb8d661abc17d86bc839b04740e643dd87ba158a29ac3130fad1106220831706321f5a220c7d106361f4a1eec2f50136022c02284d907ba11041d2869a888314d41ee82f500960114220855187b61aca220c53509b20f7417a809b011601141d284410d6d139e20584208883139c35682fb0d710f761ee84d905ea026c045804b0882154418d83130aa60e943e845538136022c02584e7074a1f0a2a8c2f500961f4c299c09b01160e92220c2f505fa0c24183844107b61f32220c30706120f7426c82f50136022c27383a50fb90f7626c82f50136022c1ee8309074a1c021eec4d905ea026c045804b0df61bfc1cf831b06261bf437c82f50aca0b4c1ee443d8882121c21e44d98a660c6418b84d905ea012c1ed87d68a6f0d0c22945338a6614d61e6855e8a67012c26c804504b61aca280c07d06dd139e1db83dc89b30114180830305fe096c35e44c7808e011426344d18136026420044cd899a13442ae83d30aa113461e783d10aa5133629b8533079a14d2082c6a5020a1a72263c4c5098e1a64023804501fb03f434e44c7808e1314022869e898b131408181090de1131637980ff0e0912d6081874689631fb428044af893a12b6256852e833f067c423824488d7012c0248221881610fa102c44f08a210e20e6c23704ed055e0ab80f4822700a4058805a80e311b42098438800b0d8c153834c8007081405384b48003099c0f480030226000400282208007131c26284d9095e07340018070844307fc25841a9856a124a0bcc08b01120a9c01b801e808310ac031844902f201040d484cd09a20884273846a89fb142427e455b90ae156a366c13d027600bc04145698816107a2b0c23501ba)) (q (ReplayFast.packedGroup 6 0x5d432e46a5803a076c0f0821501311a8e0ea81fa85ab0b541df469f80360034073469980d6012410c86e283cf1d4c36d86d303ce1b5a07fc71b0dea03fc351464187e61902326c64d0c52193a326c6290c8b190c1f9865682171914318864c820f0f5c01287ac82031a9408086f102161a72080c10702021a62134c2fd061e1aca082c1050d3d072e0e58268899b20d43de814b0999204e0b084008edf075422c476d868611623b5c36706da1d5e05b807e893318a424c432380560c8a3a9c7530ede07ac3ab475383da07a43a9470d80c211dc1c384588e0b0cf440f436386c621d2362c23104910dce15783be839f0dcc17b81ce884b103421241ef817e07ba217c42f0ed907be107881282f705ec0f781dc8d83061c0f1435f8556217a181c35f0ed50bf617e86af06061f2a17ec2f705fa1ada270c24509c200d4074469f8e8a1a7c08387048a9f153c0f581e70d89153e36081e90e190ffe13f84ae82470ffc2a780a281a3034409146f781761bda430c0e310ed20a616980648a5706d41a944fd80ce14fa1f0c8290a56150a19bc33709fa0f82414c0670a85097e12f822f1051210e033852a8a43148422b45498a920b2c032420189160802033c06900ce210a42ec3db1095088e00d83af07da088c1f341a185b20682026c1d5009a07ec05a80808fd3086c22a458d8b160e542bb44ed81722192274c11d0dc1100e27684e884eb100c13a858c8e0f032400f415d84aa09640ae857f01e903ce1f680f307cd1b5616983b8852f0d0c14b414b82b61b520a1c1470286052c383402980521fa2134c27f04d1215e06380cb07d1142619f82b680a30294028444b842a078a220c4410a12112a086c1b1037d0416082810d02061c72424c01901cd211e06480e686ef061c0ed42e585460ddc172404f8042013a3b5c37b0ed5088e0ad812281f3057c07c417782ee079c111483f8892069a41bc383055a0bca419c113037920c61a183ec90331fac1dc480585160a7a3fec34b07cd1fe612e84e08fe709743fc47ef807218ca250c3611091075e250849c83a3075c0e882068f37053c091475f816e0dec1b08081001a0d32353c75f049a1e6a2b5c4a1103112d638f84b50d4d0f8e08883e28ad315ac1ca855684570b342b44151818a0542112c22b044a028a3f6c19709cd1bde015805a8d4b1bdc35280ff0e391aee047809108e90bee04e809f08e90196032806b06d9055e0ab82fa86131f843ea83090d751fa60588082814f103c163841e8003029c000476d8866124a3aac495087d16160a781288233007c08c878e8347068c2c244c5845e217207ec4c50d3e03f434c475185a60dba375c2c707560efa36cc06700d209ea319c06b0c651b560b082768417082c3b686d903d61d52368c79703d21baa105c20b03ce07b436a420b8da207a43a84073823601ca0efc20b03bd1f9e105820f08a91f2610581da873f02341cf477382f607823acc231048d191e0ac81288c670a9c00f45598ab2169a314c72d0c660fdc3234627869620ea1a7c34f07d916163f884d10b09161e24a82390925161606c82468b070a94268457f84b2033c249457d8f0a1d640f387728ab316f40e585ce8a23036400f44d1846608d400f4239847208ec00f41898312078a235c7eb003e036c1dd44038afa16141fc857e84eb161c1f9858281930324065849280e70ec41f44013881a075422a845900d609d420181d5081a116422a838700e6004c245806b085a15641a0877b08d61fca201c1d5081a116422a838708060d32147c2850fdd09d6039811d051e09e42688510802701ac13d8275022a047414280a300260d34149855880e701cc11581f88bdb12441dc45798c4e15e41e885ec8af718a42bd83d10bdd141e19b83f90a4e141c1f047bd823a0fb2293c3f90a4d1df63e38244840f081c2e5820704621ef407182490efa15942b387c88fa7020c09e40d7882a035a20bc417003d1f3e16183be8f9306640c687c70fd60efc1dd82bf07b51f1e0c68199003d1ef6103862c8efb00643be44b188c212c4203463187ea0fdc318457d87ea0fdc2be47b790e61c021e4c0f107e60f8c28383c88a270e6428944fd89fa112a3dac3f3080d13ee1f984fb07c51ea609d813d005e03b23d3c4cd07d90e7e04f839e8f47033c07b4207840e08c43ff451b8a360f82211c19b08451e861fb84a489ff00cc09f444589fe111230bc3f90c2d1e262308498869f0e141a74771887e1d6e0db832e89ab002c00e82dc86ff102c26a433b86fe0cec1b3454980ca01ac04480970a9112ce3bd8274804b15ec0128628840f081c2e1435381ea094a103c35305b20b3416382070462038c43b8249032214c43c4420786a612cc1d48207023a0fb41c2877089670d4c16984b2889b117c22643538eb60d4a266c385080110e621f8439035e11d21a9c4cd01c60d4c259479f87460cb2259c5cf0b8e170419b84b28f1f09dc13c80690ef51e36033806904f11e263bd801f0efb0464380477b847a08fc00f45558aaa0db23bcc20b03b91be615b801e86a7213c1df83530df20db23adc3a90a9a081c08e83ed070a1d6c200477185a61dae153834e8dbb0cdc2ad44b787e6146c3f3403f807e12da1adc7a90f420d6c36e4765892a06c4205843a8df304dc20f86f9084d1d8e21f843b0ebb0e2c176475b813a) (q (ReplayFast.packedGroup 6 0x142620a82e9057a0ebc2844557811a155a111c263032608a42508851044607d2375c38108e91b8e164836e8db70c843a346d7820a14420a5c11f0dae0fac248814a8daf047c1f6444f891e08cc11a844f083d056613184f081df03440ac80ef048d13c607184f1048e1b2e16782bf09a11b1e3698199031a1b2a33dc43d0cf61b1a369c2450496037c26846cb801e134412346c787ce122439b46c1813a077435c40198466006235cc28706e11ac614a813a83f307e40fa46ad81c61bac2fd83bb075a06921fec3e107fa0dd43ff86ab858e08cc29e46a78226071a34ec2fb051919be166842688d70b1c2354665819203a2110c40b04420a943b14633875a063a30cc2a5083d063e0c7819d003d17ce04780a10745160e35d85828b0f1b9c39d812f0e991616080851184ea1eb218fc31f036e08820fcc6b903f110861f0842708420b64288456985a6213c36a42d7858a107a0a1c427058a0b5a020c73b0faa1f643b387930efe1f8c0a1804086770cec2004565900e03222b1c2bf08d5157e20e88468aaf05bc08b86cc81e70ea4079425184a209622a9c3a909250946117825101ea0314123453d81ca14f22a5c40102b60fb22a2c075014505f61d4817c8a832054197453d81ba007a0bec6f302f9138e26387f289bf031c07444a18462098c428415382a6145c0b9426b85fa0fd41fc85f2849f038c43084a083af03c413f824f09be075c27183f104d6043c08444a189420eea29dc229106611ca29cc46d08de028a29ac46d00e20e0c40f44bf830e07821e4c06f0cdd044608883c8827f012c22d4021804204fa124c2c30e5d050608981408033006412443c5845a12fa003c007078901a60038068870f001c1c34359800e0d62250c0070941062e003818a814f001c05344d5800e1352133c00704cd035e00380d685df001c17744c1800e13021afc00706bd14c600387ee83df001c0f74513800e161a288c007105d048e0038122897f001c25f44f3800e2062259c0070965089600382248233001c08c44eb800e18ca0d1c00703450a3e003828e88d7001c23544d1800e134211cc0070471133e0038512898f001c3e344c3800e1dea253c0070f1d0b5e00382d6889f001c2a54339800e218a15cc007101d0a8600384c280bb001c02e41a5800e1fc2051c0070145007e003801e81ff001c3f540d381a60faa04dc38d0801022e00383590ffa007a028c4930097001c2794049800e1df2023c007031a1f1c20c8386808b154c2274023899e0ce2010c5850281004616183b8801f001c06f8510800f00840038011001e008c0768263008e011429c83d70209008e0118021098e14e2010c29d0c3100460108011004613c42a0402384c61502008c619053214c416482cd0c3208a40248045000e00440d286190042026c023804501c6158c43785390ad203fa010c54100420dd42b2402180420124023853505261862010c00f000e03a4131808b0c3208a403f804b008e011401185390a7a14ec2af85450a6203c438c869d0d8e0084028806f094e155c27582c90e2e0a8415c41a5834a070a30cc5410092011413181c48bf7038c41584910775156e1ef834c8783038c1e044ff8d4e1c72278c0e3077e1244123447b859a1fda201c1d904f50dde01b84fe8603114c22c821506ed0bde23d84810f2d0aee32483f50ca1073e3e687d705ee1f7202fc7d50fb60c043f0402786ba009c17b82a1039e100c15d403f80be00fa220c46108810f163f583be87870f141e383c30f710f163dd83c50f7d0ec6328865f0cba196c2ad864886f3010c1bc84f0870f124c1acc3b1075e007a0f6c35903da1b2c1ae873084df1dbc1c3882684b70244046840080d301a412d40d182b209bc06845f7811a027c1d243f387ea0fcc2fb45f9808a00ac38345f188320d2c22d457f8fbe11f43c8455d891a114a2a9c5fd079e15d2234c4690cc9128624883ab075a1f1c415444f8b0217d41e9863680770dac01d836688971b54246883c88770b4c42e4373870e0d3218bc46f103d06560ba87ae8317062c0ca801e86230c443a0847d0e950c46240847b0e850c2e24584910d81088e247848b0922061c0c0844b087505261cb83930c3102fe3c6880881570cfc11140538156014a000c1490001029605f8582809f0294027405180420142183c37b0941053e09a814e847708ec2bf404186f2010217fc2a506e50bf62f885fb07ee17e217cc215089e2082134c26905fa0c1c17f82f90d5909a6134831706220c2c35843178f860c5c355426984d21f120fdc487091e07ea208c3f7095d029e16980a7083e123420883bf0aa61572361c0f10e6515ae078856a897b0ccc25e833089af055426b456b84fe15aa334c38d08e9198e4258303105909a613487d08c1308a430444698cd2198c23486668cd3118423186608ccb1994335845f0cd1160e1c083a48a9f1164229821508ed01b6036854f0d85132610b81b2826704cc26487b489ab03841db86f8883b1a7c20e88070016039a165c2cb084d1316025858283db0d64394406d80da153c38581ed0e210066005801901d1099e00c801d09aa0b5c16f4177806e1472057c0af04ce05da20bc13d005e04ea177c22f098a105a092c0c70249053e063814f02490206017808083f72054177400588b207ec1c380048d6718a432b41758c02) (ReplayFast.packedGroup 6 0xb6a069c12504be049400683c10af6098c0cf830b09fa068c00d82d7034a034c09fc5750bea175406086c2824b00341e08025024a034c3004125801a0f04012812502ae17ba092c39d09ea0df41b68075074900ee0ba803a81a70c64069830d061e1af2069c6b706261f72060c60f0bd60e542fe40b98fb21f8c224877e801b098c006408780aa061c3db86b90249017e0a781e480ab08c438086c1024901262dc85b10b5215bc2d785070b6d00d61f9821b087900ae22d821b0181003600680870942022438383db07760374015801d04660122015c00d010e1284046822d0172022438383db0776037407a82670772024414f8813008a015405d802d02f20a94163882d0c02017c085803507260e5c015861c810f034c006808702da14740a68561048a05fc1258825038e210c11984c509a218043e483b7044e08b4161813f026107ee26e8309060a1e920f9c86708b104fe1cf813e83e31b8414181bd819a094a043c1930afd008e01180868293165408584b481cb06c412840d3801a05341228233049603940a4817f0a7e00b40b683b7054a1aac16180d30c0105de2b785b10b5216ac2d985af022216620b6c14d07b600342f68244829b00341ed819b0332063423f814d108600b415281310c01053600683db10861c1c1dc404587a201120a4c1bd0019034e1ce8130814b08bc14f403b808a01843f2816d029900b626881f08057042c0a483970c2d0036131800d005a0914125848b091e00ac33240378372080201ac7330fa20f1c31c402d801a098c01d802d037606dc0cd818d0326203443284ed006a023c046809101760a7c1ec857b06de00dc27a80a502ea11dc3b486e90fba1f343eb835d0fc9029620980d30dfe080414682f9048e137c13d4037801a098c43280bb0326203401d819b005a063401a836f0af60f64048808f036e029401b817508ee1da43ee87cd0fae1f941ab825c814b00344328263037613b412d857b07b20a7c05d808d011e00ec0c9819b005a0634406841301a6207c22c828d10b21d641f580e9063609ac04cc4dd00bd0066147852508b100360068263038e00640cd826307b2115a01ac2db05be0a9c04c801b0832116410a8034806f13d443581fb08a500660068263038e00ec1ba8263033206340c98037003217ba01bc41305be0a9c22c801b062e00d60ed80e90eb1006600c81990af60f641ba803b08260034131803504d2071421b80370cca040201bc269086a0bdc2c74019832606642bd83d90076104c0698375001a098c01a8547073a0a7c08284150ada1d6433280e90912006c06382df10621dac3af83fb08610036131803b0452029400c8037048a05fc1258425091e1f24291800d02ee0f642bd81570c0105de27a875d08b50296131819b07b215ec0ca819b044e08b4131803b02ee15ec1ec80a50d6a180409882ed054a126a0bbc03b044e08b4131803507b204142ba80a507b215ec0f9819b026213d40bb82db093510c613a858682ef104c0cd881f08b20da4218817710d102962fb80a50982207a22bc57b032910ae29c81af103e0d1c05143a189ea116209fc3a10702130404b813e87fb1c3422a43d588aa115c035804a86331f343e583190d5d0d761ae825d8856184a126c79d0e3e09343b0403b84c600ec2bc83d507fa1eba069c25d01a50b7616e839d054a04c2117c08f045d105630585f70a2e0e92117c09d02e506961ce845f034900d6185822f00690fce20a843d09b20ada128c22f092a0954145822f092a0942135c59d04d6161a0c8c531054e064416f42fd84361a72135c26b05fa0fcc2ff416d82da127a26ec6390c920fe432f44a190ca016c072824a87a70b0c27843d187a20f4c1e6858087a3162c1e8863688ff0e74133845f8112025c1d242678e0e0ee41dd82c301ba099c02442f785ee1f943ca847f0fb9083e230845f0c75042e306810a83e314f412340d38ff2128424a80c88077098c2f7862f0af60f5431884dd053e1d1430884610f621aec17d8583041e1eac26c86690c360e5c01d836b0f5a1acc0f8837101a513761ea857b0d6a137431546318af60f5431882950e8918c62bd83d50c2211843d885830c571eac1cb862a8c23165c32b81670b49127e24f86108b3f160431b81670b3d176e2c580f10bb5188e17d809a87230e44311410b8c6a19541fc810a8c1b18c4320810a8c17028440b444382c2204c050828c817b02f41d14035848a091c01a87f485ab11a416a43fd8c16199c32d844307fa0dd433045478d6a137201bc037049505360a6860c85b30b64070884086af0d5c1ae86e4834b0b5c0d2814289e3099c123434f87520d3c08444ef867e0fb216ac0610f61099e24882d482b321840ac4015802a099a270c86109e1103e43086ac85af103c16b44d587561f3a259c3b509a900160028454894308bc27042678016099a053c829014d108e3c684b28347068c369437584c6102c0cd842306ea00de01b8522861713bc07b8235048d06f6131854701ca128411481bd03021a9a0fbc2b7091210fa0dec851032606f4089805b03ee023c18546a783261a9c0fb41df83be06fa28ec199006e092a263c53d098e092a0bbc2310a3a05dc0cc86c485ab08cc29e82d509a11c1e1318491075a0eac02446f9832e15fe11481c685ef0bdc2bf46f58be61baa378c4a1040d)))) (q (q (ReplayFast.packedGroup 6 0x1fc1b385b501aa1274296852f0946141432e80370c3e0c440f682090bb6167a01bc0150336120c2c686511016168201ac497048600d432683fb092e05dc24982b508321dac03084690ee600c43cc878303d21bba01ac051010d009e06e8843002a063413184c7001a0afc383830b005a066c0c981990852035c17482b7066a00dc1e5802701be09f402a834b0a1200d40188295036e0cb41c78143029a03542dc414d829a1044328414d888218f20a1c63f0cd61044329405584fa037400a818d04c6131c00682bf03260fec02a864d068e0a3c02c8295065a12d41c7858b095e165a013c00d057e0adc0138133053e03bc22181088267049c26b8108804f0cd41d8864d07f60cd41a080310ce61a2c34386510c92009c28d412587f60aec25a84af0b1100de00682e9057e1c1c0cc826304ce0cbc1948059036e17cc01b40df853e0dc402f84d7045e022c0ee405f80be0a7a06ac5a50c220f24312402d90860054121818d001a06ec113822d036a00b406c805d01be045405182e701aa0cbc198835f03de180a08ac1150091037e4218015005a01740068159036a06ec0c982630616037c012829d020a03dc088820d016504461d7811709de155a06ac0d50019037e006802d01ab05641eb40d3857a133c19640b98d521d24081872080730f5c01286d6805b0054421803904c6066c0c68199005a18b2059c4ff0ae501b61fd865b0c9a02e2024c28703c900e600a81bb1086090c0cc800d003603a438382bf007201241974039801a00540cc801b01d20afc4218707036a08b411381bb048601241968037092e00e40d4817b00960ada01cc0150332006c074800d10861c1c121804904c60c2c1e5819b00720a4c1b8404985d20ac43024039803603a415f81b5045a089c0dd80d5065a0e3c01b849703520adc20c80f30072058c2348132807306ec1fd821f08d2052406f8484806f006c06b843d07e607dc1c0801986820e8a00ac03704c6092c122848b091e08cc3f98843007217e4006805700b208d40bf8019037e00540ac82e308e607d409c818109a60a7c215853502c20e8c04583d7004a1ebc3d587ad0f0a1204085401584c606fc12582450916123c11987f3108600e42fc800d00ae124429180150d96088c17481f5040a0ada00cc03704c6092c122848b091e08cc3f98843007217e40068059092205fc03681bf003201240d984c9013a028414f8401024e0fa2024c491035e0ba437e85090aae028c34c838d07cd0066131817f006e06fc18a800d00da0564122802507ae1fcc01c80571086113c1198235003206cc092821907a90066131817f037e0c5412582450916123c11987f3108617e40068059046a12440d782e90dfa006417d82fd09b20a7c15b80b3057a082c02485ac803310ac038816f053e191c00c813d068200a2036c00d04c6091424580370496123c11987f3108600e42fc805700b2113c24880d502fe005c40685230d960c2c1dc83cb06460adc0df8315002a10e437e834b08ba0fec069817700da044409981630b3e184414f85db0c5209f420884810d0104ce09f85a50c8617a432781330cad04fe31484990a5e1414203865081a7079c0bb4037801a034c0ac8263048a00e4125848b091e08cc42185f9006e04fc0a0c3d7004a0b52092c02507ae01841fd8124827f003413182450072092c245848f0466210c2fc803702fe089c114813183b60ff2094c3a30651034e1318843001a00e402b82450496148c365849101a60ee2092c4690cbe18a43f140d3801a098c122848b0fe6210c01c80570616092c29186cb0452123c11985f9006e05fc11381db00b2113c2488323056e0cd41fe806108d2197c06986390ca2142c32c41118b4618fc2ca85e30bce194c088864a806f0ba401b403984c600e40e340f787f6144201cc263048a0034421844f0c5a098c3f98227007209141198235091e1244421800d098e1b2c174832d0dfa0adc3758381068221ba06fc51509ee18e432f86490bbe149c2c840d38c7a17840a2859281330c540f9821908b5016e1a084ca807709540da829e807309140e182330365005e35a860b053d005626480a5036500361318015001a00ec06c80e301be1fec37b80390226016c047808d045a0a7c1b7836b0322005a01dc263002a003412584ed028100e61ed8263002a003406c80df0ff61bdc089804500b60224047808d012208b4363829f003a04f412d80170336049401c828301ca04a40ba82f10116073c01d403984c6003400a805b01121b1c00e808f011a005c0c988590336096c02283db051a180408e86f10132012c1d040178fe605fc146401587b6003406980f704c6005416285490345005600680d301ee098c09f8045002a00e416f801700360aa409882ef032904c6131830b02620534080413181a6005401c800d01ee098c09f82df054e0a9415480450aea04c42fb8142829b0054069800d01ee098c09f8045061600e416f82a7054a0aa4082813507da1ebc30083fb03f5050e40e830907ce09d209fc86101c60f4a00ac00d01ee098c12580d9002a15240a1401581a6098c28e800d0bf6005412580d909d60914248817f01ee0b7c30082a502620d942fb881d07ce04a409e829d038d03de069800d024a066c069800d024a103c401857b0fe603dc131851d05ba0e7409f4125849e) (q (ReplayFast.packedGroup 6 0x540c984fd033213440c68525002e1324248819b0032001c1dd862c800f0f5c01580068033098c0068015033200043fc8759048e064c27e84d1046a063400785250c16005c28783d501a2054c221830b092206ec00c83d700720cc4197830307dd006626a86cb10de0cb200bc60b091e122c17486fd087208042378035036e0a340f9808d054e1e7a007c26300021fe4185800d048e122c11a8015032613f40cc84d1091e12443ac819b031a005c27083d7004a003c00c82ad05ce0c040f08061004e0a7c0b781710146100410e83e7036e1612013c227045a06ec0518101022203da00cc3d700320a7c0b78171004e07840308029014208740db84bd065e0af42f9402980c200941eb81b3014600a427f808300420d141f3881d05ee1772013c03706960d040418020803306d4020400f891e122c174800f0dfa080421c8381036e0cc200bc26300021fe4185800d048e08d400a819309fa0664268848f09221d640cd818d0032076c0168017036600ec01381bb0082040426282e706660ef44378025015603da013c29f02c61e6c26b83bb07d2009427f80270bb101060dd832f02020afc01280b2807700641fe4017891e122c174800f040210e40da8016805b098c00080150326003412384fd09220f5c36583be804f11a409f4019844e0292007c43f00e206d40db831501320a7c01a82a7017a0cb2000c001002a098c00c80d9001e0a0c0e681150a56017a007c01901c6036400080150332066c0c9818d04c603941eb802507c2138c007828b0a4a16d40438359004e011c0308469026e1e0414986d0801f098c07280d90486064c0c6802d001e0b52016c09d035a0d4a007c1db001d00a615e84cf065220dc173854506d1009e2f885190115003e007848707f9006600a8019033618b200cc01900020a0c03380dd002a06640c9818d04c607c40da80de8033098c00080e5002a090c0068019004e0b240c28267091212341d5809702ba0bcc3ad4027801a006406e8001002a06640cd818d004e12241dc82bf0ace007a013c26301ca0054121800d001e0a2c07a8259036e009c0448097074612f2013c18d001a138c1af854080330374131800101ca00540c983b70032009c243802d07f60f84271864d0d4a00d40308028806b0d0422c402d8a9a02ac271402784c6000400a82430332064c006800f05160a2407a8259036e0f84271876b055a034a00cc3b5076e0f2c06e82630002039400a81990336064c0c680850032121c013828b05121494077804707f60ff4386802c804f121c0138253036a0c540d6829f07fa1c3409984d7005b1934014c4690d2d009e243815101ea033440d829f013a027c084886907fa0d4430f864d06b5006600a819303320214131800101ca090c0cd800f04fa0a2c07780f5008e09641fd81b5036e124c14a801907c2197c025864d08d20524092806109021e6200cc3fb017209d437686bf0e9e05ac39e400f8076054412b4001802a064c27e8243033206340138001001e0d64266400f802a064c27e818d004e003c00081150032090c131802d0332003402f8285040e106424b82ab056600a426783668053081c14a84590a9e09c404887d2800300540c984fd031a009c0078019005a090c0cc8263000204441ac8047024e0a7c221849705660f9a000c2630616009c07180d9002a064c27e818d001e04ac00c802d0486066c00683fb0092009424b8001057a1a9401484c90c16191c2878815056600d409c864d0f261f6437387e3107e1dfa01ac3fb09ba0102014c2b300b900061318015031a090c013802d0032064c27e800f01c60c2c0248035092e009406c82b30002191c07b8295020a00a409e4001892e038c01283fb061613f4007812b04860a7c09a8139102a00dc03081e100021c941e1878b0eee1b7c3e0820f034d000601283fb0c9a1dfc3c9873b00021b9a01bc419006d00d601283fb0069017614f813906d9012601380e307ad00de2298459042a07ca015c325038900664218015004e017406c800d02b200b4121818d0326066413180d705d20f5c00c8207022a012406a8489050a00dc2988453085e14e402c81c4803300540cc818d1086009c06c805d001a0ba4016819304c600641d781110a1200ac0238135053e110c17e828d042e19ea023c7a707d100ae06a844301150066006802702b2098c00a8199031a090c42180d900ba00941eb830b01ae00b40c983fb003218bc32687930fc2012423e84890fc610bc17e84ff0bad0066174804901aa182c29280190a6207cc04e86470055006624482e9008e0adc19480590031035614f816f02e214e4215843c80930ba41558770804f00b44218015048606340cd819904c6009c07480cb018e012424b80d5070e03cc403827b08a20fb2024c0150332009c07480c7005a210c121819b0326098c00683d701aa03cc0f280491002031c13d82130196104c41880c905c200da079c01710ae135c409829e81ab009c1318087804a0f5c02ac3fb0c9a1eb201bc04700b200dc15c82eb0651011e0e28437065d00de02c85390db500d608587ac804f210c00a818d04c6003438380dd098e0afc1dc802701ba210c00a818d04c6131c00682bf0e0e0c2c01682430336064c0cc83cb092e00d42a98047056a018423480f307da0f9c06f811f07e2135c12d881d04fa) (ReplayFast.packedGroup 6 0x21c24b802f0002210405980d5014215341658751005606743b580850732013c40e80a9102602742538189017100be0008841005e02b42af808f07ca147a01fc3a9009a0d841f6401980fa0b24032839910820064016804d01b6045c01f801e81570ea441b882d071202aa05cc06108d2156404dc6a10e7e040c3894099800211ec2e540878592019400340858dc60db41938606810311842e7407b8002171a031c26100c6026200cc07d067e0af41b640138e56004c00c40478fda1824023806c80df08f420140638816107c205869b092a139c18f82c107c20b4411c837f08160c740c780cf0192040406a40538b82166c03785a6809f08bc150402b85a6109c20f87f7014e0b5c069802a804f0cf40438452803307540138018809b04f40848155011d002624683ad07520eac00e804d0012007a021c36706de01ec021403f844a13940fe401d803a106c0e9803e808701ac042403f88aa0dcc22c403d851e09da011c2bd013500361e78410800700341aa839500a6119c23283f70172000c1fd83dd07be00f40b3816902ca008c40984010d0a056c0af827f0cf200fc33b4023870a0e24346868900c6010c1518022807b000c006835507ba0e5409584d70cf9000e0068355072a014c233846508c60fdc05c8693073a0bd4001867f081202f4281837d06f6136c345868f07c60a8c25d82e480070e7417a816702d20594001837d06f61a2c34782a300c60de2001c39d05ea0e8c43780bb016e1a043368673007a013c254800280a70fdc37d8069074e14b429783cf079a128c28284850812020434b86930be60e0423b83a3085202ec3368053088a12aa040c12b07ba096c34a838d0802056c33c812d025e19d404086708173111c23080b907ba188c34a40b98d2e1bd4349400d801a01e600085ca80730e5c1e680d6801b01e400684f9007201b2006c07907ee031c1cb83cd01ae01a4202845d0a06136c1f1800d0b9e02e42e340798c3e01e430a847b0aee1884060c167018101e600685c080731e8429785050072035200cc40d08aa033400c807881b311b438240178832005a06bc46100d10356000857081a70ea41f488410de614ca068c121069d031e00085be81830f3c1fb84b0800b065c00240ad805e031c09b80e68143216c07c80a08157152c1fd40a18f460fa204cc261018101fe03f820680f31f9c0fc406d80021732034c3f7095a1bea02dc0010b9d002e005884880ab0f7c1fd4037846e1b64003c001000d00d60b880a28067038407f402982c20ce2013c40d085a075402d84c300d90016206801303aa1094002876d006500960e5827f03fd004600085c2801f00042dd40078b96001c00785c304c207c4166822b07ca1fdc04c877303bd003e13080070b9601e41ed804504c2030401b805505aa103403440078b96001c0db8825001e19bc0d882610281003e0db8825037209840898211015a00441ec857b0afa169a003c5cb04c2001c01386f9001e03ac01283d70069003e13086f9036206ac16687f70052003c04cc26100c211a42ac8774804f001c2e5826101320f642bd80eb004e00d613081b100aa0b54274840d006902662e5801184c20f6c0228011006f005401b40078362172c04c800704c200941eb80d105a9001e2e58099059a21043fb81b104c2001a04cc0990b85009e2868026813309841ed8045108a015203cc4890131001e03083fb0c9a001a024c1eb0155011e0e4844c804f065c3f682290c12084429d80a1009201e40d581ad09d20d6402381e302361034013801e81a31fdc16685c2819b10341fe40c1892a102c3b281b10eaa0e2c060822708ea08843fb40c18362102c24a823b0eaa043430c818e8023004422586330da902e6206853680b30fdc20288530949009e1a5802700b102ce34f84d4815716cc2b781670b3102960708377077d02861fd864d073a005402283db0fb5026e00b8341056d00b6070802c81331234248815c802b005432983910c1d01a641c85370eda20c412d815b00d1023e1d48046801301e4004408d813a027c23c408b8ac613ca013c02708a502161a0801e80ff0214246807e80b301cc02c4087867a0e041b3408586861ef203fc3430a6e0a5c0a5809a80e301c408c407790b603ec11f827680e30764211406d83aa208c1378077051d019e1a183a9059220b4418815b0675017e1fc833680230eac008405d81b612ca02cc6c9011500fe0a3803e809b1dbc137834c804315341d48512801300240708020805308dc1418855015a00a2024c16f100901060d0846a800b07540024033809a00cc351403b866a117441d4039879e1c8a01bc39d0f5500d60d581ad026100b6167884080571554017875700fe0d9c0488470805306f413b4027871a153a00bc2e9002d0066047809108ed005e15682e70a9d005630d80c0801f1de405681c4800f11a43d94001801a098c0008247046a00540c987f909fa066426884910eb20634185800f0a4a182c22180170992143c00384e107ae009401381c500b2006419082f70c5d006600c83e7054e0cfc09440198c8e1ac2003c00f04c600043ac87f90c16003400a8193048e13f40cc84d1031a149400b850f0992110c185848f0922066c0a980d100320ab41f7845b00520bfc003802500d900a60dd80fd0b2100661318001048e003c3ac87f9001a))) (q (ReplayFast.packedGroup 5 0x123c11f802f0f5200341ed801700b900360458015008a1f6a002c04f0046081c01480a3010600f408a8491047e130c002800d01d9008e39582068027004c03580890126025404b81230071004e02782070052004c0118039004a0e342ae402983a209ec13c848f0fd1004e0278207002601bc01084170232130c00f827b005a096c014402182de00d2009c0130042009200dc10f003613ec06a404f8002000a01cc01b0071002600485a6809b0b4c03c402f8e5a1912004c02f0011011e1cb80c680830f34063403b87be0eca01cc3eb00f500961f6807a80470d2403d4021869601ea00dc11d00f5004e1d7807a801b0eac12440058832008a001c5cb0ba21fb400180250ba6004c036805b08c617042e2805f00f6170c0cb801b0841000e2e180050b7a00942e085d30b9217441ca800305b21714006827f0b7603541e7805900d201b422e802f0816189c010400d801a0352001c5c90ba216f42e980030b3500162e9807b0ba200142e440258ba2174c2e4800500f6170c005843a8013174c02d85bd004a16ec02d80090a86018c03c401d872a1702004c447005e01841308682800b00242cd80050b7a000e00185c4801300e402d840d07be150c28685c1003a0e542e180090b8a01041e58069007612da020c041077100e601c85c2800b001402d83f50f1214a425c804680731b742e0800b018e00e42e24005800a01e2024c0530ce1006e00d80d0807f198c03d402f8ba602042e8402d80e601ea015c3a900f500661eb800f84d20cac063400b8002172c00583fb0002003c16483e4801f00ac2a8400b801e019c06a800b09f2197432d86510c721684060865e801f0b2400c80d505922104071800b09f2021c03f85e50ba6003c0eb86370ad61712005c0670592210406a808701420ea400084970016029c01680ad00fa04e408483ed011e01fc0be83851026023425f8469005e17142ef8299028900be23485c50bbe03c438487270e261c0c38780af0e2900b600580a7010e125c00082c9005e05f41b782c91082036c016884d075215341cc8327007e045c40e83c5105a070419f8183003d00be00582c900330064280400b810e125c0338001059221042a680b3005e002c1f28565031611ca005c2c900ce021c24b80011082002c05583a9009a15942af841d00ae124c120804f023e01240b9839b06590126043849707520b2442080670002013420e84930aca002c120804f04e6157c02b817d005e018406a80a108d217142ef809b01e21c2436780490e1d013e0338001010e125c1648841009a159400583a9083a124c120810907da023c1c28813013a02fa026c0670592) (q (ReplayFast.packedGroup 4 0xf84003400b803601b4000800b00320f2c2e885c50ba6172400680588033018423480d5003217141e785c88033006400687de803300441ee87e3005e00fa005c01100160f6c00c80108037004404c8011002e0f6c00cc56900f1005e1ed8045073a00543484013800216f2007c5c9008e1742006c00d0b9100160008005006e17242e2801b0b75003600e85d0800b1b84027820700de004c0028091001a04ec20b86cd001e09dc148804f040e03640118055005e125c00b80db020d005e025801f00a20aa4013400f809e008c24784c3004e0b1403c400d809e008c006809f0dc2081c014806f002604ac1328295053a0a6c13b8077091e114c236838d036600bc38f87870f3a1cd412680c304060a02006c091009e081c19e834706f60e0c366829504ee01c424883771022029400c4005809e008c1038029004204f420b8005060e0034058801300ea156c09e8307054e0ab4007832d07b500360378363010600f411f8042800b004c02a804f040e00a401180210276105c09e806f0026001405b80b50162003414880170066032c01d82a9055e006200bc04f040e00a4290826d082e04ec0098023002e031406a802f0969005e028804b0a9e114c21981c4801b013c01182070052008409e813b082e001405b807500de004c0f2827700e2) (ReplayFast.packedGroup 2 0x10b8a00042e980050006002c0178007000217242dd800f00820ffa002c0050025000e0088099000a0004001800880170004001801100160014000807908f60022005c011002e0134008802b0e5d001600080030002172c0058001000a004439c800d006208ac1ce801500910036273800a800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13690 : (runProg 6 (evenMask 217) (s13690,get4 s13690 0) p13690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h96 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s13690 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1135 7),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z5696 u50 50) u60 60) u124 124)⟩,⟨Z295,(R Z1574 u32 32),Z2897,(R u58 Z6521 58)⟩,⟨Z550,Z1824,Z3758,(R Z7165 u116 116)⟩,⟨(R u65 Z849 65),(R u71 Z2013 71),(R (R (R (R Z4874 u60 60) u76 76) u107 107) u124 124),Z7684⟩⟩,⟨⟨(R u1 Z36 1),Z1198,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z5748 u60 60) u124 124)⟩,⟨(R u71 Z332 71),(R u1 Z1663 1),Z3333,Z6828⟩,⟨Z644,Z1851,Z3868,(R (R Z7255 u28 28) u116 116)⟩,⟨Z909,(R Z2079 u120 120),(R (R (R Z5045 u50 50) u60 60) u124 124),(R Z7745 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1282,(R Z2664 u116 116),(R (R (R Z5815 u107 107) u120 120) u127 127)⟩,⟨(R u1 Z389 1),Z1741,Z3427,Z6903⟩,⟨(R (R Z704 u94 94) u110 110),Z1903,(R (R (R Z4306 u26 26) u60 60) u124 124),Z7439⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2188 u110 110) u122 122),(R (R (R Z5371 u26 26) u60 60) u124 124),Z7793⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u96 (R u84 Z1425 84) 96),Z2827,(R (R Z5864 u60 60) u124 124)⟩,⟨Z484,Z1763,Z3575,Z7017⟩,⟨(R u71 Z751 71),Z1954,(R (R Z4644 u60 60) u124 124),(R Z7594 u28 28)⟩,⟨Z1074,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z5504 u60 60) u124 124),(R Z7849 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1146 7),(R (R Z2478 u46 46) u64 64),(R Z5702 u120 120)⟩,⟨(R u71 Z318 71),(R u96 Z1584 96),(R u121 Z2956 121),(R u58 Z6633 58)⟩,⟨Z557,Z1828,Z3799,Z7201⟩,⟨(R u65 Z856 65),(R u71 Z2021 71),(R (R (R Z4883 u50 50) u76 76) u112 112),Z7698⟩⟩,⟨⟨(R u65 Z62 65),(R u96 (R u84 Z1219 84) 96),Z2613,(R (R (R (R Z5759 u42 42) u60 60) u107 107) u124 124)⟩,⟨(R u7 Z339 7),(R u65 Z1694 65),Z3353,(R (R Z6846 u28 28) u116 116)⟩,⟨Z651,(R Z1865 u116 116),Z3882,Z7266⟩,⟨(R Z940 u20 20),(R u121 Z2115 121),(R (R Z5220 u60 60) u124 124),(R Z7756 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1339 u94 94) u122 122),Z2735,(R (R (R Z5826 u50 50) u60 60) u124 124)⟩,⟨(R u65 Z421 65),Z1749,Z3452,Z6909⟩,⟨(R u7 Z719 7),Z1911,(R Z4396 u112 112),(R (R Z7451 u28 28) u116 116)⟩,⟨Z1023,(R (R Z2212 u41 41) u59 59),(R (R (R (R Z5401 u26 26) u60 60) u112 112) u124 124),(R Z7801 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2836,(R (R (R Z5871 u60 60) u124 124) u127 127)⟩,⟨(R Z488 u76 76),Z1794,Z3632,(R Z7032 u116 116)⟩,⟨Z773,(R Z1973 u118 118),(R (R Z4716 u60 60) u124 124),(R Z7628 u116 116)⟩,⟨Z1079,(R (R Z2344 u110 110) u125 125),(R (R (R Z5586 u60 60) u124 124) u127 127),Z1079⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1167 71),(R u121 Z2542 121),(R (R Z5706 u120 120) u127 127)⟩,⟨(R u71 Z322 71),(R u128 (R u96 Z1639 96) 128),(R u121 Z2963 121),(R u58 Z6673 58)⟩,⟨Z609,Z1833,Z3825,Z7227⟩,⟨Z899,Z2041,(R (R (R (R Z4892 u50 50) u60 60) u76 76) u124 124),Z7723⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),Z2656,(R (R Z5793 u107 107) u120 120)⟩,⟨(R u71 Z361 71),(R u65 Z1701 65),Z3378,Z6864⟩,⟨Z663,(R Z1869 u116 116),(R Z3947 u112 112),Z7278⟩,⟨(R u84 Z952 84),(R u121 Z2128 121),(R (R Z5290 u60 60) u124 124),(R Z7765 u28 28)⟩⟩,⟨⟨(R Z164 u20 20),Z1373,Z2764,(R (R (R (R Z5841 u50 50) u60 60) u112 112) u124 124)⟩,⟨(R u65 Z430 65),Z1754,Z3506,Z6955⟩,⟨(R u71 Z736 71),Z1921,(R Z4478 u107 107),Z7508⟩,⟨Z1051,Z2251,(R (R (R (R Z5415 u26 26) u60 60) u120 120) u124 124),Z7823⟩⟩,⟨⟨Z268,Z1487,(R (R Z2872 u120 120) u127 127),(R u58 Z6081 58)⟩,⟨Z503,(R Z1816 u107 107),Z3645,(R Z7043 u28 28)⟩,⟨(R u96 Z798 96),(R u7 Z1981 7),(R (R (R (R Z4797 u26 26) u60 60) u76 76) u124 124),(R Z7646 u28 28)⟩,⟨Z1105,Z2401,(R Z5672 u107 107),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),(R u121 Z2550 121),(R Z5725 u112 112)⟩,⟨(R u71 Z327 71),(R u128 (R u96 Z1650 96) 128),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z6738 u28 28)⟩,⟨Z631,Z1837,Z3830,(R Z7250 u28 28)⟩,⟨(R u84 Z904 84),Z2057,(R (R Z4935 u60 60) u124 124),Z7731⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1276 121),(R Z2660 u116 116),(R (R (R (R Z5805 u50 50) u60 60) u107 107) u124 124)⟩,⟨(R u71 Z365 71),(R Z1734 u42 42),Z3388,(R Z6876 u116 116)⟩,⟨Z689,Z1897,(R (R (R Z4042 u60 60) u76 76) u124 124),(R Z7381 u116 116)⟩,⟨(R u84 Z1002 84),(R (R Z2183 u110 110) u122 122),(R (R (R Z5312 u60 60) u124 124) u127 127),Z7778⟩⟩,⟨⟨(R u84 Z186 84),Z1391,(R (R Z2770 u118 118) u125 125),(R (R (R Z5855 u50 50) u60 60) u124 124)⟩,⟨Z472,Z1758,Z3524,Z6988⟩,⟨(R u71 Z745 71),Z1928,(R (R Z4548 u60 60) u124 124),(R Z7527 u28 28)⟩,⟨Z1067,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R Z5472 u42 42) u127 127),Z7837⟩⟩,⟨⟨Z290,(R (R Z1497 u94 94) u125 125),(R Z2877 u127 127),(R u58 Z6273 58)⟩,⟨(R (R Z544 u76 76) u107 107),Z1820,Z3735,Z7145⟩,⟨(R u1 Z823 1),(R u7 Z1996 7),(R (R Z4864 u42 42) u76 76),Z7667⟩,⟨(R (R Z1126 u94 94) u118 118),Z2413,(R Z5680 u112 112),(R (R Z1126 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1137 7),Z2463,Z5698⟩,⟨Z296,(R u96 Z1580 96),(R (R Z2899 u54 54) u64 64),(R u58 (R Z6565 u28 28) 58)⟩,⟨Z551,Z1825,Z3759,Z7187⟩,⟨(R u65 Z851 65),(R u71 Z2016 71),(R (R (R Z4875 u76 76) u107 107) u127 127),Z7686⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1203 u20 20) u32 32),(R (R Z2610 u116 116) u122 122),(R (R (R Z5750 u60 60) u120 120) u124 124)⟩,⟨(R u71 Z333 71),(R u1 Z1672 1),Z3335,(R Z6843 u28 28)⟩,⟨Z646,Z1853,Z3875,(R Z7256 u28 28)⟩,⟨Z910,(R (R Z2080 u112 112) u120 120),(R (R (R Z5054 u60 60) u120 120) u124 124),(R Z7749 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1322,Z2672,(R (R (R (R Z5816 u60 60) u107 107) u124 124) u127 127)⟩,⟨(R u1 Z398 1),Z1743,Z3428,Z6905⟩,⟨(R u7 Z707 7),Z1905,(R (R (R Z4308 u26 26) u60 60) u124 124),Z7443⟩,⟨(R (R u84 Z1020 84) u116 116),Z2196,(R (R (R (R Z5380 u26 26) u42 42) u60 60) u124 124),Z7798⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u96 (R u84 Z1431 84) 96),Z2830,(R (R (R Z5866 u60 60) u120 120) u124 124)⟩,⟨Z485,Z1764,Z3591,(R Z7020 u116 116)⟩,⟨Z758,Z1957,(R (R (R Z4666 u60 60) u112 112) u124 124),Z7613⟩,⟨Z1075,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z5506 u60 60) u120 120) u124 124),Z7850⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1158 71),(R u121 Z2535 121),(R (R Z5703 u60 60) u124 124)⟩,⟨(R u71 Z319 71),(R u96 Z1585 96),(R u121 Z2957 121),(R u58 Z6641 58)⟩,⟨Z561,Z1829,Z3803,Z7203⟩,⟨(R u84 Z891 84),(R u71 Z2022 71),(R (R (R (R Z4887 u60 60) u76 76) u112 112) u124 124),Z7701⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1222 96),Z2632,(R (R (R (R Z5772 u42 42) u60 60) u112 112) u124 124)⟩,⟨(R u7 Z340 7),(R u65 Z1695 65),Z3357,Z6856⟩,⟨Z652,Z1866,Z3883,Z7267⟩,⟨(R u84 Z945 84),(R u121 Z2117 121),(R (R Z5233 u60 60) u124 124),(R Z7759 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1340 u94 94) u122 122),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z5835 u60 60) u120 120) u124 124)⟩,⟨(R u65 Z422 65),Z1750,Z3471,Z6911⟩,⟨(R u7 Z720 7),Z1914,Z4408,Z7482⟩,⟨Z1032,Z2242,(R (R (R (R Z5406 u26 26) u50 50) u60 60) u124 124),Z7808⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2848,(R (R (R (R Z5872 u60 60) u120 120) u124 124) u127 127)⟩,⟨(R Z489 u76 76),Z1797,Z3633,Z7033⟩,⟨(R Z779 u32 32),(R (R Z1974 u110 110) u118 118),(R (R (R Z4722 u60 60) u120 120) u124 124),Z7636⟩,⟨Z1082,(R (R Z2345 u110 110) u125 125),(R (R Z5661 u60 60) u124 124),Z1082⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1169 71),(R u121 Z2544 121),(R Z5712 u42 42)⟩,⟨(R u71 Z324 71),(R u128 (R u96 Z1641 96) 128),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u58 Z6677 58)⟩,⟨Z620,Z1834,Z3826,Z7237⟩,⟨(R u84 Z901 84),Z2042,(R (R (R Z4899 u60 60) u76 76) u124 124),Z7727⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1270 121),Z2657,(R (R (R Z5794 u60 60) u107 107) u124 124)⟩,⟨(R u71 Z362 71),(R u65 Z1703 65),Z3382,Z6865⟩,⟨(R (R Z675 u30 30) u46 46),(R Z1870 u116 116),(R Z4002 u76 76),Z7283⟩,⟨Z969,(R Z2131 u107 107),(R (R (R Z5296 u60 60) u112 112) u124 124),(R Z7767 u28 28)⟩⟩,⟨⟨(R Z166 u20 20),Z1388,(R (R Z2766 u118 118) u125 125),(R (R (R (R Z5850 u60 60) u112 112) u120 120) u124 124)⟩,⟨(R u65 Z431 65),Z1755,Z3517,(R Z6957 u116 116)⟩,⟨(R u71 Z739 71),Z1923,(R Z4486 u112 112),(R Z7510 u116 116)⟩,⟨Z1056,Z2260,(R (R (R (R Z5417 u26 26) u60 60) u124 124) u127 127),(R Z7825 u116 116)⟩⟩,⟨⟨Z287,Z1490,(R (R Z2873 u120 120) u127 127),(R u58 Z6089 58)⟩,⟨Z514,(R Z1817 u107 107),Z3663,(R Z7072 u28 28)⟩,⟨(R (R Z806 u76 76) u112 112),(R u7 Z1984 7),(R (R (R Z4811 u60 60) u76 76) u124 124),(R Z7648 u28 28)⟩,⟨Z1114,Z2402,(R (R Z5673 u107 107) u112 112),Z1114⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1175 71),(R u121 Z2551 121),(R (R (R Z5736 u60 60) u112 112) u124 124)⟩,⟨(R u71 Z329 71),(R u128 (R u96 Z1651 96) 128),(R (R (R Z3233 u59 59) u61 61) u64 64),Z6743⟩,⟨Z632,Z1838,Z3854,(R Z7252 u28 28)⟩,⟨(R u84 Z905 84),Z2069,(R (R (R Z4950 u26 26) u60 60) u124 124),(R Z7737 u28 28)⟩⟩,⟨⟨Z88,(R u121 Z1277 121),(R Z2661 u116 116),(R (R Z5810 u107 107) u127 127)⟩,⟨(R u71 Z367 71),(R Z1735 u50 50),Z3390,Z6878⟩,⟨(R (R Z701 u94 94) u110 110),Z1899,(R (R Z4114 u60 60) u124 124),Z7392⟩,⟨(R u84 Z1008 84),(R (R Z2185 u110 110) u122 122),(R (R (R Z5325 u26 26) u60 60) u124 124),Z7779⟩⟩,⟨⟨(R Z189 u76 76),Z1392,(R Z2771 u125 125),(R (R (R Z5858 u50 50) u60 60) u124 124)⟩,⟨Z473,Z1759,Z3545,(R Z6990 u116 116)⟩,⟨(R u71 Z746 71),Z1931,(R (R (R Z4584 u42 42) u60 60) u124 124),Z7547⟩,⟨Z1070,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R Z5492 u60 60) u112 112) u124 124),Z7843⟩⟩,⟨⟨Z291,(R (R Z1498 u94 94) u125 125),Z2884,(R u58 Z6321 58)⟩,⟨(R Z545 u107 107),Z1821,Z3737,Z7153⟩,⟨(R u65 Z843 65),(R u71 Z2007 71),(R (R (R (R Z4866 u42 42) u60 60) u76 76) u124 124),Z7668⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z5686 u127 127),(R (R Z1127 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1139 7),(R (R Z2475 u46 46) u64 64),(R Z5699 u120 120)⟩,⟨Z298,(R u96 Z1581 96),(R (R Z2902 u54 54) u64 64),(R u58 Z6581 58)⟩,⟨Z553,Z1826,Z3762,(R Z7192 u28 28)⟩,⟨(R u65 Z853 65),(R u71 Z2018 71),(R (R Z4876 u76 76) u112 112),(R Z7693 u28 28)⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1210 96),(R (R Z2611 u118 118) u122 122),(R (R (R Z5752 u60 60) u124 124) u127 127)⟩,⟨(R u7 Z335 7),(R u65 Z1689 65),Z3351,(R Z6844 u28 28)⟩,⟨Z647,Z1859,Z3880,Z7261⟩,⟨Z915,(R (R Z2081 u112 112) u120 120),(R (R (R Z5056 u60 60) u124 124) u127 127),(R Z7751 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1336 u94 94) u122 122),(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R Z5820 u112 112) u120 120)⟩,⟨(R u65 Z415 65),Z1744,Z3446,Z6906⟩,⟨(R u7 Z710 7),Z1908,(R (R Z4362 u60 60) u124 124),(R Z7449 u28 28)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2198,(R (R (R (R Z5388 u26 26) u60 60) u107 107) u124 124),Z7799⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1447,Z2833,(R (R (R Z5868 u60 60) u124 124) u127 127)⟩,⟨Z486,Z1788,Z3611,Z7023⟩,⟨Z762,Z1963,(R (R (R Z4686 u50 50) u60 60) u124 124),(R Z7616 u116 116)⟩,⟨Z1076,Z2336,(R (R (R Z5575 u50 50) u60 60) u124 124),(R Z7851 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1163 71),(R u121 Z2538 121),(R Z5704 u127 127)⟩,⟨(R u71 Z320 71),(R Z1605 u127 127),(R u121 Z2961 121),(R u58 Z6653 58)⟩,⟨Z564,Z1830,Z3806,Z7204⟩,⟨(R u84 Z892 84),(R u71 Z2023 71),(R (R (R Z4888 u76 76) u112 112) u127 127),Z7713⟩⟩,⟨⟨(R u65 Z64 65),(R u96 (R u84 Z1225 84) 96),Z2651,(R (R (R (R Z5777 u42 42) u50 50) u60 60) u124 124)⟩,⟨(R u7 Z341 7),(R u65 Z1698 65),Z3373,Z6858⟩,⟨Z653,(R Z1867 u116 116),Z3884,Z7273⟩,⟨(R u84 Z948 84),(R u121 Z2119 121),(R (R Z5266 u60 60) u124 124),(R Z7763 u28 28)⟩⟩,⟨⟨(R Z162 u20 20),Z1358,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z5836 u120 120) u127 127)⟩,⟨(R u65 Z424 65),Z1752,Z3500,Z6912⟩,⟨(R u7 Z722 7),Z1919,(R Z4412 u120 120),Z7483⟩,⟨Z1044,Z2247,(R (R (R Z5410 u26 26) u60 60) u124 124),(R Z7813 u116 116)⟩⟩,⟨⟨Z247,Z1484,Z2863,(R u58 Z6017 58)⟩,⟨(R Z490 u76 76),(R Z1813 u107 107),Z3642,(R Z7034 u116 116)⟩,⟨Z780,(R (R Z1975 u110 110) u118 118),(R (R Z4745 u50 50) u76 76),Z7639⟩,⟨Z1088,(R (R Z2346 u110 110) u125 125),(R Z5668 u42 42),Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u71 Z1171 71),(R u121 Z2547 121),(R (R (R Z5715 u42 42) u60 60) u124 124)⟩,⟨(R u71 Z325 71),(R u128 (R u96 Z1642 96) 128),(R u121 Z3059 121),(R u58 Z6685 58)⟩,⟨Z628,Z1835,Z3828,Z7247⟩,⟨(R u84 Z902 84),Z2044,(R (R (R (R Z4901 u60 60) u76 76) u120 120) u124 124),(R Z7728 u116 116)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2658,(R (R (R Z5799 u107 107) u112 112) u120 120)⟩,⟨(R u71 Z363 71),(R u65 Z1704 65),Z3385,(R Z6867 u116 116)⟩,⟨Z679,Z1871,(R (R Z4014 u76 76) u107 107),(R Z7359 u28 28)⟩,⟨(R u84 Z997 84),Z2166,(R (R (R Z5301 u50 50) u60 60) u124 124),Z7776⟩⟩,⟨⟨(R u84 Z179 84),Z1389,(R (R Z2767 u118 118) u125 125),(R (R (R Z5851 u112 112) u120 120) u127 127)⟩,⟨Z440,Z1756,Z3519,Z6978⟩,⟨(R u71 Z740 71),Z1924,(R (R Z4506 u60 60) u124 124),Z7518⟩,⟨Z1058,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5452 u60 60) u124 124),Z7827⟩⟩,⟨⟨Z288,(R (R Z1495 u94 94) u125 125),(R (R Z2875 u120 120) u127 127),(R u58 Z6149 58)⟩,⟨(R (R Z541 u76 76) u107 107),Z1818,Z3670,(R Z7132 u28 28)⟩,⟨(R u1 Z814 1),(R u7 Z1986 7),(R (R (R Z4847 u60 60) u76 76) u124 124),(R Z7651 u28 28)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2404,(R (R (R Z5678 u60 60) u107 107) u124 124),(R (R Z1124 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1177,Z2556,(R (R Z5737 u112 112) u127 127)⟩,⟨(R u71 Z330 71),(R u128 (R u96 Z1652 96) 128),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6754 u28 28)⟩,⟨Z635,Z1846,Z3861,(R Z7253 u28 28)⟩,⟨(R u84 Z906 84),(R (R Z2077 u112 112) u120 120),(R (R Z5000 u60 60) u124 124),(R Z7738 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1279 121),(R Z2662 u116 116),(R (R (R Z5812 u60 60) u107 107) u124 124)⟩,⟨(R u71 Z369 71),Z1739,Z3413,(R Z6879 u116 116)⟩,⟨(R (R Z702 u94 94) u110 110),Z1900,(R (R Z4246 u60 60) u124 124),(R Z7395 u116 116)⟩,⟨(R u84 Z1017 84),(R Z2186 u122 122),(R (R (R Z5338 u26 26) u60 60) u124 124),(R Z7780 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u96 Z1421 96),Z2825,(R (R (R (R Z5860 u50 50) u60 60) u120 120) u124 124)⟩,⟨Z476,Z1760,Z3546,(R Z6998 u28 28)⟩,⟨(R u71 Z748 71),Z1937,(R (R Z4594 u107 107) u112 112),(R Z7550 u116 116)⟩,⟨Z1072,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R Z5496 u50 50) u120 120),(R Z7844 u116 116)⟩⟩,⟨⟨Z293,Z1553,Z2885,(R u58 Z6329 58)⟩,⟨Z547,Z1822,Z3738,Z7154⟩,⟨(R u65 Z845 65),(R u71 Z2010 71),(R (R Z4868 u76 76) u107 107),(R Z7671 u116 116)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z5691 u60 60) u112 112) u124 124),(R (R Z1128 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1141 7),(R (R Z2477 u46 46) u64 64),(R Z5701 u127 127)⟩,⟨(R u7 Z317 7),(R u96 Z1582 96),(R u121 Z2955 121),(R u58 Z6617 58)⟩,⟨Z555,Z1827,Z3763,Z7199⟩,⟨(R u65 Z854 65),(R u71 Z2019 71),(R (R Z4882 u76 76) u127 127),(R Z7694 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),(R u96 (R u84 Z1213 84) 96),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5757 u42 42) u107 107)⟩,⟨(R u7 Z337 7),(R u65 Z1692 65),Z3352,(R Z6845 u28 28)⟩,⟨Z649,Z1862,Z3881,Z7264⟩,⟨(R Z938 u20 20),(R (R Z2082 u112 112) u120 120),(R (R (R Z5206 u26 26) u60 60) u124 124),(R (R Z7752 u28 28) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1337 u94 94) u122 122),Z2719,(R (R (R Z5821 u60 60) u112 112) u124 124)⟩,⟨(R u65 Z418 65),Z1746,Z3447,(R Z6907 u28 28)⟩,⟨(R u7 Z716 7),Z1909,Z4392,(R Z7450 u28 28)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2207,(R (R (R Z5395 u26 26) u60 60) u124 124),Z7800⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1461,Z2834,(R (R (R Z5869 u60 60) u120 120) u124 124)⟩,⟨(R Z487 u76 76),Z1792,Z3613,Z7031⟩,⟨Z771,(R (R Z1971 u110 110) u118 118),(R (R (R Z4688 u50 50) u60 60) u124 124),Z7627⟩,⟨Z1077,(R (R Z2342 u110 110) u125 125),(R (R (R Z5584 u60 60) u120 120) u124 124),Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1165 71),(R u121 Z2541 121),(R (R (R Z5705 u60 60) u120 120) u124 124)⟩,⟨(R u71 Z321 71),(R u96 Z1638 96),(R u121 Z2962 121),(R u58 Z6661 58)⟩,⟨Z599,Z1831,Z3823,Z7214⟩,⟨(R u84 Z894 84),Z2030,(R (R (R Z4891 u50 50) u76 76) u120 120),(R Z7716 u116 116)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1265 121),Z2652,(R (R (R (R Z5786 u42 42) u60 60) u120 120) u124 124)⟩,⟨(R u7 Z342 7),(R u65 Z1700 65),Z3376,Z6859⟩,⟨Z654,(R Z1868 u116 116),Z3885,(R Z7276 u116 116)⟩,⟨(R u84 Z950 84),(R u121 Z2126 121),(R (R (R Z5283 u60 60) u107 107) u124 124),(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨Z163,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2761,(R (R (R Z5837 u60 60) u124 124) u127 127)⟩,⟨(R u65 Z428 65),Z1753,Z3505,Z6916⟩,⟨(R u71 Z733 71),Z1920,(R Z4420 u127 127),(R Z7486 u116 116)⟩,⟨Z1046,Z2249,(R (R (R Z5413 u26 26) u60 60) u124 124),(R Z7821 u116 116)⟩⟩,⟨⟨Z267,Z1485,Z2864,(R u58 Z6041 58)⟩,⟨(R Z492 u76 76),(R Z1815 u107 107),Z3644,Z7035⟩,⟨(R u96 Z787 96),(R (R Z1976 u110 110) u118 118),(R (R (R Z4782 u60 60) u76 76) u124 124),(R Z7641 u116 116)⟩,⟨Z1103,(R Z2347 u125 125),(R (R (R Z5670 u42 42) u60 60) u124 124),Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u71 Z1172 71),(R u121 Z2548 121),(R (R Z5718 u107 107) u112 112)⟩,⟨(R u71 Z326 71),(R u96 Z1649 96),(R (R (R Z3069 u107 107) u124 124) u127 127),(R u58 Z6705 58)⟩,⟨Z629,Z1836,Z3829,(R Z7249 u28 28)⟩,⟨(R u84 Z903 84),Z2047,(R (R (R (R Z4903 u60 60) u76 76) u124 124) u127 127),Z7729⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1274 121),Z2659,(R (R (R (R Z5800 u60 60) u107 107) u112 112) u124 124)⟩,⟨(R u71 Z364 71),Z1706,Z3386,Z6874⟩,⟨Z683,Z1879,(R (R Z4022 u76 76) u112 112),Z7378⟩,⟨(R u84 Z999 84),Z2177,(R (R Z5308 u60 60) u124 124),Z7777⟩⟩,⟨⟨(R u84 Z183 84),Z1390,(R (R Z2769 u118 118) u125 125),(R (R (R (R Z5852 u60 60) u112 112) u124 124) u127 127)⟩,⟨(R Z462 u42 42),Z1757,Z3521,(R Z6980 u116 116)⟩,⟨(R u71 Z742 71),Z1925,(R (R Z4546 u60 60) u124 124),(R Z7520 u116 116)⟩,⟨Z1064,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R (R (R Z5471 u42 42) u60 60) u124 124),(R Z7828 u116 116)⟩⟩,⟨⟨Z289,(R (R Z1496 u94 94) u125 125),(R (R Z2876 u120 120) u127 127),(R u58 Z6213 58)⟩,⟨(R (R Z543 u76 76) u107 107),Z1819,Z3719,(R Z7133 u28 28)⟩,⟨(R u1 Z817 1),(R u7 Z1990 7),(R (R (R Z4857 u60 60) u76 76) u124 124),Z7656⟩,⟨(R Z1125 u118 118),Z2407,(R (R Z5679 u107 107) u127 127),(R Z1125 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1182,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z5741 u50 50) u60 60) u124 124)⟩,⟨(R u71 Z331 71),(R u96 (R Z1653 u94 94) 96),Z3326,(R Z6783 u28 28)⟩,⟨Z641,Z1848,Z3866,(R Z7254 u28 28)⟩,⟨Z908,(R Z2078 u112 112),(R (R (R Z5027 u60 60) u107 107) u124 124),(R Z7744 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1280 121),(R Z2663 u116 116),(R (R (R (R Z5814 u60 60) u107 107) u120 120) u124 124)⟩,⟨(R u71 Z370 71),Z1740,Z3422,(R Z6881 u116 116)⟩,⟨(R (R Z703 u94 94) u110 110),Z1902,(R (R Z4248 u60 60) u124 124),Z7433⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z2187 u110 110) u122 122),(R (R (R Z5361 u26 26) u60 60) u124 124),Z7791⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u84 Z1422 84),Z2826,(R (R (R (R Z5862 u50 50) u60 60) u124 124) u127 127)⟩,⟨Z483,Z1762,Z3574,Z7005⟩,⟨(R u71 Z749 71),Z1951,(R (R (R Z4614 u60 60) u107 107) u124 124),(R Z7593 u28 28)⟩,⟨Z1073,Z2295,(R (R (R Z5497 u50 50) u60 60) u124 124),Z7845⟩⟩,⟨⟨Z294,Z1566,Z2888,(R u58 Z6337 58)⟩,⟨Z548,Z1823,Z3756,(R Z7156 u116 116)⟩,⟨(R u65 Z847 65),(R u71 Z2012 71),(R (R (R Z4869 u76 76) u107 107) u112 112),Z7682⟩,⟨(R u7 Z1132 7),(R (R Z2451 u112 112) u127 127),(R (R Z5692 u112 112) u127 127),(R u7 Z1132 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13690 ok13690)
