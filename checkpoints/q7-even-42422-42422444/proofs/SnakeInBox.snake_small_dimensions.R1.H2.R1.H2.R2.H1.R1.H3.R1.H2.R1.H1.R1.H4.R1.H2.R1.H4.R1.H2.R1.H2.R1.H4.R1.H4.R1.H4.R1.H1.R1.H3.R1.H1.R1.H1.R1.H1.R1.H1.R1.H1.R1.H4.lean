import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34677 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1026915279751708696) (lf 792718203792261146) (lf 548875)) (node (lf 8707709976289488486540) (lf 900819985864589366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 139653681234026) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 747672311913824264) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 6641602571436743295004) (lf 792723701350400036) (lf 11879456909)) (node (lf 105015642841255) (lf 9150548933142830039098) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 1130507970007253012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 14631256219) (lf 126454307012636) (lf 828759095439196208) (lf 14631256219)) (node (lf 140200551866551) (lf 16643981376) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273252903) (lf 137999850209318) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 1071933684510670860) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952352403462) (lf 9150620983040286703660) (lf 111057654382666) (lf 88859811120685952352403462)) (node (lf 118760746287240) (lf 9150639015030982262860) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856897071) (lf 6789032397843495747592) (lf 62129856897071) (lf 62129856897071)) (node (lf 3449251) (lf 81370840350740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 1144014369366392856) (lf 7969759139746015428640) (lf 73735)) (node (lf 4362477613) (lf 7896161326730020814902) (lf 4362477613) (lf 4362477613)) (node (lf 119311307415701) (lf 1130491476527284232) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 855758700689211400) (lf 2007229) (lf 2007229))) (node (node (lf 12147990677) (lf 7379517370382741323804) (lf 882795693897973796) (lf 12147990677)) (node (lf 3825655833) (lf 8634112156672061128762) (lf 3825655833) (lf 3825655833)) (node (lf 14832853197) (lf 1130534358420930582) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 7231844329804901122060) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 98967589650476) (lf 855785089639366712) (lf 103914386186381)) (node (lf 5033746499) (lf 112163608428616) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243913) (lf 1130525564072607792) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490133) (lf 6125012668180596998164) (lf 3490133) (lf 3490133))) (node (node (lf 3288637449) (lf 1026919677798383668) (lf 3288637449) (lf 3288637449)) (node (lf 129207314800843) (lf 8634112170965712289876) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913796814) (lf 7969660047360073564168) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 918828887084204043) (lf 7453223278585886048278) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 9887652997286160605194) (lf 136347495432216) (lf 882793493264105504) (lf 9887652997286160605194)) (node (lf 12550856883) (lf 131953610063926) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 137997836943368) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040497) (lf 909801898499457032) (lf 1040497) (lf 1040497))) (node (node (lf 18143619768341) (lf 981870486714056732) (lf 792724800862027814) (lf 18143619768341)) (node (lf 16644513972) (lf 1035937872303685696) (lf 16644513972) (lf 16644513972)) (node (lf 140202699612367) (lf 1130496975696117792) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391797) (lf 6789149493632830849036) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 900814488306450476) (lf 999900279326097464) (lf 4228112411)) (node (lf 15369609413) (lf 136352864600136) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 138001460822078) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))) (node (node (lf 90067113590792198824411146) (lf 8486457135990288580660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186096) (lf 7453178234893030866952) (lf 16175186096) (lf 16175186096)) (node (lf 13422362635) (lf 8191210135125922136086) (lf 13422362635) (lf 13422362635)))) (node (node (node (lf 81605370723245044590002182) (lf 1026938369496236056) (lf 747687703466000420) (lf 81605370723245044590002182)) (node (lf 9002839869819446395028) (lf 1053944574500143162) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 137998105100300) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 84628054252200188107210760) (lf 8412634117704157593628) (lf 909818391173873702) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 1144030862041055296) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 134701180829732) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 792710507210866700) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 8634031084182186917932) (lf 107759119499332) (lf 1351717)) (node (lf 44535120453641) (lf 8412670172889455689804) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444022773874507946) (lf 138002266128458) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3441003) (lf 792714903646765076) (lf 3441003) (lf 3441003))) (node (node (lf 1351106279510458380) (lf 8855464075059188760628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 8855491117547673960538) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795)) (node (lf 819740897712504856) (lf 7969714100451206758426) (lf 819740897712504856) (lf 819740897712504856))))) (node (node (node (node (lf 9518817198302440800262) (lf 981883680853491736) (lf 84669375315994) (lf 9518817198302440800262)) (node (lf 3288719399) (lf 12214337590) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 8855473108646722584676) (lf 1744981) (lf 1744981)) (node (lf 16712106200) (lf 6789194527430081380360) (lf 16712106200) (lf 16712106200))) (node (node (lf 792721505079361672) (lf 94568469331996) (lf 828752496758816804) (lf 792721505079361672)) (node (lf 855785096552530086) (lf 8486484160886587736122) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733439179) (lf 1103503964429336596) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326231) (lf 693631313126834188) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 139648446742556) (lf 855780693203468336) (lf 15944730714125)) (node (lf 17047216310) (lf 1080989262411497536) (lf 17047216310) (lf 17047216310)) (node (lf 108203214755541699262988326) (lf 1130511270018580522) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 8781559983183671934988) (lf 3457357) (lf 3457357))) (node (node (lf 15436529831) (lf 819754092523339828) (lf 15436529831) (lf 15436529831)) (node (lf 118760746287240) (lf 9150548947436481200212) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438291503) (lf 630578721601978376) (lf 69826438291503) (lf 69826438291503)) (node (lf 3219847) (lf 972858890352525332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 1053944574500093976) (lf 7231952427191074488352) (lf 1122313)) (node (lf 132503030833297) (lf 8634031089679745056822) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 1130500272620437512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1126034063100707004) (lf 855758702970912776) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 116560313417877) (lf 9150404801462079504412) (lf 909817291662245924) (lf 116560313417877)) (node (lf 35737953542169) (lf 8855491099955487916090) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 7969714092754625363980) (lf 3457321) (lf 3457321))) (node (node (lf 121506572181645) (lf 9371756731943835041836) (lf 7969876246530466807864) (lf 121506572181645)) (node (lf 55531042054213) (lf 8412670170690432434248) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 134702523007032) (lf 7047274569) (lf 7047274569)) (node (lf 3424599) (lf 693635711173345300) (lf 3424599) (lf 3424599))) (node (node (lf 7046733833) (lf 8043681235024925491252) (lf 7046733833) (lf 7046733833)) (node (lf 128657491853515) (lf 9150666041026793046100) (lf 128657491853515) (lf 128657491853515)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385)) (node (lf 1080958476085461003) (lf 6789149499130388987926) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 10537279629) (lf 1117002666804314136) (lf 972865486348402720) (lf 10537279629)) (node (lf 1387139475112869908) (lf 9371981917422762115126) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 118761685926038) (lf 1103466580496564236) (lf 118761685926038) (lf 118761685926038)) (node (lf 925761) (lf 972852293282758664) (lf 925761) (lf 925761))) (node (node (lf 31338296188951) (lf 1053928081825726492) (lf 7453313359374526644262) (lf 31338296188951)) (node (lf 1414164371814629402) (lf 1144024264971190336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 139652943790286) (lf 1130507970812559392) (lf 139652943790286) (lf 139652943790286)) (node (lf 3522869) (lf 747674510937079820) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 1026915279751872556) (lf 882809987549134910) (lf 6375858207)) (node (lf 56630687883331) (lf 9150611991234194735176) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545428901930) (lf 1130525565414785092) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457381) (lf 6493992585651732906004) (lf 3457381) (lf 3457381))) (node (node (lf 12483657899) (lf 117659824472116) (lf 12483657899) (lf 12483657899)) (node (lf 1062962225558880396) (lf 9150639020528540401750) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 6789122469836043321352) (lf 974899) (lf 974899)) (node (lf 14227767307) (lf 8781532967083465801750) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 1140957193) (lf 15435874328) (lf 6494019616045590200356) (lf 1140957193)) (node (lf 34638307581975) (lf 109963645616186) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 137998105182220) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244301) (lf 666609717644263436) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 1071947978162110502) (lf 50031738724379)) (node (lf 12685058205) (lf 1080981565829988416) (lf 12685058205) (lf 12685058205)) (node (lf 13134550210374361710628) (lf 134701180911652) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3547567) (lf 828739302619283468) (lf 3547567) (lf 3547567))) (node (node (lf 6778429477) (lf 8855401020266358947884) (lf 999910174259494982) (lf 6778429477)) (node (lf 48933703852101) (lf 119860458373196) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 16845176912) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 8191183112428646236180) (lf 3285391) (lf 3285391))) (node (node (lf 97318390292621) (lf 9150639001836842729524) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 9372026973210245202010) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 8191093033839028895752) (lf 2040053) (lf 2040053)) (node (lf 918820090991050776) (lf 7453223280784909303834) (lf 918820090991050776) (lf 918820090991050776))))) (node (node (node (node (lf 1613961) (lf 1053941275965161496) (lf 6789140497428692369440) (lf 1613961)) (node (lf 4228243499) (lf 1080963973643763766) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 9150666049822886068324) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056427) (lf 792708306576998408) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 98966515908636) (lf 7231979450987862016036) (lf 1220629)) (node (lf 1515577) (lf 9371927876426256826426) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 8191048000041778364428) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 9150611967044938924060) (lf 882802290967740464) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 1117019159478976576) (lf 35738356162593) (lf 35738356162593)) (node (lf 15503999142) (lf 1130525563669954602) (lf 15503999142) (lf 15503999142)) (node (lf 3211601) (lf 5903633724897170210836) (lf 3211601) (lf 3211601))) (node (node (lf 7046750245) (lf 8633895980591412068404) (lf 7046750245) (lf 7046750245)) (node (lf 58829979607107) (lf 126458065109076) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090831) (lf 6051198663690790535176) (lf 132507192090831) (lf 132507192090831)) (node (lf 112155286503435) (lf 6789122477532624715798) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 13490069641) (lf 116553870213144) (lf 7969822190140798730272) (lf 13490069641)) (node (lf 16107577488) (lf 8486466144289054965814) (lf 16107577488) (lf 16107577488)) (node (lf 52232775721031) (lf 1103489669972656136) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523604031) (lf 7969876220142187741192) (lf 8523604031) (lf 8523604031))) (node (node (lf 47832447000599) (lf 8043618171436002656284) (lf 1071946878650482724) (lf 47832447000599)) (node (lf 4362543129) (lf 9372026955618059157562) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451415) (lf 1130507970409906202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 6493992581253686394892) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939724) (lf 9150404810258172526636) (lf 101160439038008) (lf 8117414157133615939724)) (node (lf 117111747322053) (lf 119860189937736) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 138001057972280) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 6051252713483388846100) (lf 3473755) (lf 3473755))) (node (node (lf 7046897673) (lf 9150485879449511854132) (lf 7046897673) (lf 7046897673)) (node (lf 44535388921869) (lf 8855419057754612645974) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 675614715594063880) (lf 7584210993) (lf 7584210993)) (node (lf 1026922976333217803) (lf 747680008495218710) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 112710479126669) (lf 981901273039798296) (lf 87967910199328) (lf 112710479126669)) (node (lf 101716973740197) (lf 900822184887844922) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 1103472078054785036) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 5903624713299868942348) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 7896107269240841109532) (lf 828753597881057318) (lf 48930482233365)) (node (lf 105015911276715) (lf 1117004865827602496) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 1130525562998865952) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7010528436916257636364) (lf 3359035) (lf 3359035))) (node (node (lf 10625473221738958618640) (lf 1144008871808335916) (lf 972881980096708670) (lf 10625473221738958618640)) (node (lf 98531217821735768159698950) (lf 9371981927318366765128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 16442327110) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408231) (lf 6494001592850987663380) (lf 3408231) (lf 3408231))) (node (node (lf 15704998059) (lf 8486484157588052852788) (lf 15704998059) (lf 15704998059)) (node (lf 1695823) (lf 128657491050586) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 720650712538939400) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 15435874315) (lf 6051252716781923729434) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 2214731785) (lf 17046683672) (lf 7969759141945038684196) (lf 2214731785)) (node (lf 93696104703966975552176150) (lf 112162668904506) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136354006221012) (lf 1130534357749841932) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162383) (lf 6272568601973985820684) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 9150539909450900865052) (lf 7453313361573549899818) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 1026940568519524416) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 134701181108260) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342661) (lf 7453340366678639755276) (lf 3342661) (lf 3342661))) (node (node (lf 15369347237) (lf 9150566939844758159404) (lf 6979977286) (lf 15369347237)) (node (lf 48933166948361) (lf 126457528238156) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 138004682096744) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 855765298430066708) (lf 3391859) (lf 3391859))) (node (node (lf 103915728511141) (lf 7527109351664846848054) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 136354743648356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495)) (node (lf 1035913683047514136) (lf 7453232287984164061210) (lf 1035913683047514136) (lf 1035913683047514136))))) (node (node (node (node (lf 1351829) (lf 100059853537304) (lf 6494001599448057430048) (lf 1351829)) (node (lf 7449600047) (lf 109963377180726) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 9372063014101892137072) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 828737103596027912) (lf 2056413) (lf 2056413))) (node (node (lf 46732801155093) (lf 8855247889082935050268) (lf 855774096133701668) (lf 46732801155093)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 137998776188950) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 6125039685380314759180) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 9150666010240467468316) (lf 96764003221552) (lf 121506840682651)) (node (lf 4362477601) (lf 1144042956669141056) (lf 4362477601) (lf 4362477601)) (node (lf 66527500755045) (lf 1130507971886301232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 675621313334919188) (lf 3375445) (lf 3375445))) (node (node (lf 3825524745) (lf 900818886352961588) (lf 3825524745) (lf 3825524745)) (node (lf 99740291233317385788735498) (lf 139652204838996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485287) (lf 7010429355525432049672) (lf 140203773485287) (lf 140203773485287)) (node (lf 10469212171) (lf 720658410730946582) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 352267) (lf 125351036977176) (lf 8191210140623480274976) (lf 352267)) (node (lf 3557187619) (lf 9371927874227233570870) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 134699301863432) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204511707326) (lf 999873890375745544) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1491095) (lf 9371783744745506291740) (lf 7010555472807673069606) (lf 1491095)) (node (lf 12416630964) (lf 963880277192015936) (lf 12416630964) (lf 12416630964)) (node (lf 12913288357382577569822) (lf 1130525562596212762) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3506477) (lf 7969732107153134878732) (lf 3506477) (lf 3506477))) (node (node (lf 2214846487) (lf 8043618180232095678508) (lf 909828285167910968) (lf 2214846487)) (node (lf 14295834821) (lf 125357748158536) (lf 14295834821) (lf 14295834821)) (node (lf 8121098345) (lf 138001460543550) (lf 8121098345) (lf 8121098345)) (node (lf 3244383) (lf 7010483405318030360596) (lf 3244383) (lf 3244383))) (node (node (lf 10920940896786848186376) (lf 7896161325630509187124) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1495239061920104460) (lf 126458199326806) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107185) (lf 675614717875765256) (lf 132507192107185) (lf 132507192107185)) (node (lf 524295) (lf 7010591492808599076886) (lf 524295) (lf 524295)))) (node (node (node (lf 13758734477) (lf 1053958868151468056) (lf 7010510435711887654948) (lf 13758734477)) (node (lf 101716973625493) (lf 981886979388473402) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 1130500272888872972) (lf 48934106505241) (lf 48934106505241)) (node (lf 3383707) (lf 6789068428839538032652) (lf 3383707) (lf 3383707))) (node (node (lf 31338296188937) (lf 8486403079600620503068) (lf 855775195645329446) (lf 31338296188937)) (node (lf 9224227824150620029082) (lf 1026937269984591936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 1103483074781839396) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 765688909446594572) (lf 3506491) (lf 3506491))) (node (node (lf 1319056) (lf 9150503889449974857772) (lf 999906875724578884) (lf 1319056)) (node (lf 57729259987013) (lf 9150666034429723279432) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234498250) (lf 16845176902) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3228009) (lf 747678908983590932) (lf 3228009) (lf 3228009))) (node (node (lf 24741897609229) (lf 131953475846196) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9150612001129799385178) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 6272631650169745866760) (lf 2007219) (lf 2007219)) (node (lf 17046683659) (lf 7010483408616565243930) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 5436088337) (lf 1117019159478976536) (lf 7231916400593078714404) (lf 5436088337)) (node (lf 101717107957911) (lf 9150539925943575281722) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1103473178103300116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 675616915288408076) (lf 3293455) (lf 3293455))) (node (node (lf 12483526811) (lf 119857237147676) (lf 909820590197129258) (lf 12483526811)) (node (lf 69823216705583) (lf 15301640256) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820014244) (lf 137999849930790) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260743) (lf 882782499758440460) (lf 3260743) (lf 3260743))) (node (node (lf 3691307043) (lf 136350985551916) (lf 1071978764487606342) (lf 3691307043)) (node (lf 57729796874249) (lf 139651667968076) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 7453367392674450538516) (lf 3539315) (lf 3539315))) (node (node (lf 130303739076749) (lf 102266795671606) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 747672309632122888) (lf 8523800631) (lf 8523800631)) (node (lf 1144000075715018776) (lf 7231889373497756303386) (lf 1144000075715018776) (lf 1144000075715018776)))))) (node (node (node (node (node (lf 286739) (lf 1116987273641295896) (lf 7453313352777456877594) (lf 286739)) (node (lf 8707709974640019669132) (lf 954863182198341686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 136355548954736) (lf 14698586323) (lf 14698586323)) (node (lf 8121032793) (lf 8781397851398063046664) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805715081) (lf 774704902110019612) (lf 7010591500505180471332) (lf 10805715081)) (node (lf 105015642841239) (lf 9371909862027747311674) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350227) (lf 1103489670777962516) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211543) (lf 6789095450437302304780) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 128653330300956) (lf 7231979457584931782704) (lf 1286173)) (node (lf 12819316918) (lf 17046683712) (lf 12819316918) (lf 12819316918)) (node (lf 61029808136231) (lf 1130534359494672422) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 7969903243938975268876) (lf 3244363) (lf 3244363))) (node (node (lf 1491111) (lf 9150638997438796218412) (lf 118754235842640) (lf 1491111)) (node (lf 13490487432) (lf 9150666036628746534988) (lf 13490487432) (lf 13490487432)) (node (lf 69826572574767) (lf 7231754255613330292744) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473785) (lf 909808493958610964) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 102258876825624) (lf 7010555469509138186272) (lf 188423)) (node (lf 7583703085) (lf 116560447045686) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 1130493675550572552) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 855758701360300040) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 100066027552796) (lf 90165322760228) (lf 14295474325)) (node (lf 8120639543) (lf 8855473085556978401338) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 1130491477735243802) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 720652910891106316) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 8633886968994110799916) (lf 855785091249979448) (lf 121506572230797)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 1130534360165761072) (lf 7584161895) (lf 7584161895)) (node (lf 3539285) (lf 6789095454835348815892) (lf 3539285) (lf 3539285))) (node (node (lf 7046832165) (lf 1053941275965259828) (lf 7046832165) (lf 7046832165)) (node (lf 119860593524939) (lf 8855473099850629562452) (lf 119860593524939) (lf 119860593524939)) (node (lf 1144046262788374734) (lf 666607518621007880) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 11543085067) (lf 738672809240461334) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 9887797112474236461066) (lf 139646432968728) (lf 882793494874718240) (lf 9887797112474236461066)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1130534357481406472) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040449) (lf 972852292208951304) (lf 1040449) (lf 1040449))) (node (node (lf 13745439023113) (lf 10469507100) (lf 7010591501604692099110) (lf 13745439023113)) (node (lf 1531963) (lf 1053952271081603136) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 1130500274231050272) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424565) (lf 7010510422517748121612) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 954857684640202796) (lf 1071957873766760504) (lf 6375596059)) (node (lf 15369674949) (lf 139651399532616) (lf 15369674949) (lf 15369674949)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 720657311219318804) (lf 3375461) (lf 3375461))) (node (node (lf 90068884532267570048622602) (lf 8634031088580233429044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 9150611998930776129622) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175169712) (lf 6051252706886319079432) (lf 16175169712) (lf 16175169712)) (node (lf 1144024264971190283) (lf 855766399552307222) (lf 1144024264971190283) (lf 1144024264971190283)))) (node (node (node (lf 1695889) (lf 1117010363385823256) (lf 7969741127546529169444) (lf 1695889)) (node (lf 9002857884217955877012) (lf 1080966172667019322) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426767385) (lf 1103492968776024076) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 666609716033650700) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107194376) (lf 9150503880653881835548) (lf 91266445082662) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 14362001472) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 137999715713060) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 7010591487311040937996) (lf 3375425) (lf 3375425))) (node (node (lf 55528894275619) (lf 9150539918246993887276) (lf 972885278631592004) (lf 55528894275619)) (node (lf 57730333745223) (lf 9150539935839179931724) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177963) (lf 1130534361910591562) (lf 16175177963) (lf 16175177963)) (node (lf 3457387) (lf 792714905257377812) (lf 3457387) (lf 3457387))) (node (node (lf 1351104630041640972) (lf 9150611980239078457396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 9150639022727563657306) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 738665110377365512) (lf 1859763) (lf 1859763)) (node (lf 837755296490422296) (lf 720660609754202138) (lf 837755296490422296) (lf 837755296490422296))))) (node (node (node (node (lf 1155209) (lf 12080021528) (lf 972862188887408666) (lf 1155209)) (node (lf 4228259887) (lf 1026920777310011446) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712106168) (lf 7010555456314998652936) (lf 16712106168) (lf 16712106168))) (node (node (lf 1543675923) (lf 8633850931400998748188) (lf 7969822192339821985828) (lf 1543675923)) (node (lf 855785096552530070) (lf 8634058113476532584506) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510733373595) (lf 1130534358286712852) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 7453178237092054122508) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 8486529180390187106332) (lf 882802288686039088) (lf 18143888187405)) (node (lf 139650796044470) (lf 1117018059967332416) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143526567) (lf 138000118366250) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 76972793921548) (lf 3490125) (lf 3490125))) (node (node (lf 3288653861) (lf 7379517383576880857140) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 5534689829625983565832) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3416479) (lf 999880488116797460) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1677860873) (lf 1116994970222805016) (lf 828750297064472608) (lf 1677860873)) (node (lf 11879678096) (lf 9371900852629469298742) (lf 11879678096) (lf 11879678096)) (node (lf 9003002017000365523092) (lf 1103483072902791176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 882780298453483528) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 9371765730346996776988) (lf 90166933454884) (lf 1237015)) (node (lf 3825639449) (lf 9150639005135377612858) (lf 3825639449) (lf 3825639449)) (node (lf 995415378645057692) (lf 1130496975293464602) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3522857) (lf 720652913172807692) (lf 3522857) (lf 3522857))) (node (node (lf 6936696433977169445004) (lf 6863008545114027376684) (lf 8191237175415384080440) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 8855392028460266979400) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 138001057890360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359067) (lf 693635711844433940) (lf 3359067) (lf 3359067))) (node (node (lf 3825606665) (lf 109963242962996) (lf 3825606665) (lf 3825606665)) (node (lf 128657491869899) (lf 119861129461846) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856913489) (lf 6493929528659879837704) (lf 62129856913489) (lf 62129856913489)) (node (lf 12080021515) (lf 7010510428015306260502) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 11611021453) (lf 13690830872) (lf 87967910117408) (lf 11611021453)) (node (lf 11363446580124630417428) (lf 9150639002936354357302) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122060287959190) (lf 1130488178260787212) (lf 122060287959190) (lf 122060287959190)) (node (lf 3162371) (lf 999873891047030792) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 1116978477548437532) (lf 828753596270444582) (lf 31337759301641)) (node (lf 1414162721943142426) (lf 13690830912) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 139652943757518) (lf 1103489671583268896) (lf 139652943757518) (lf 139652943757518)) (node (lf 3359031) (lf 8781397853597086302220) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 1035922479140831276) (lf 104458973921342) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 8634112164368642523208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 134703328591940) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506533) (lf 7010501419716539875348) (lf 3506533) (lf 3506533))) (node (node (lf 15704883371) (lf 8486466143189543338036) (lf 15704883371) (lf 15704883371)) (node (lf 1062970472097464460) (lf 9150666042126304673878) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811091) (lf 7010483398720960593928) (lf 811091) (lf 811091)) (node (lf 14362001419) (lf 909809593470238742) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 2214731789) (lf 15704342552) (lf 6789167521225479897124) (lf 2214731789)) (node (lf 93694038668630720082395158) (lf 9150485882748046737466) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762026697) (lf 1103503963892465676) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260685) (lf 8781316788803793485836) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 8486457122796149047324) (lf 7010555475006696325162) (lf 50031738740763)) (node (lf 12684992669) (lf 1117010363385823296) (lf 12684992669) (lf 12684992669)) (node (lf 1603336999258325028) (lf 137999715794980) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 7969822179145682452492) (lf 3178821) (lf 3178821))) (node (node (lf 55528894341157) (lf 119858310889516) (lf 1071967769371164742) (lf 55528894341157)) (node (lf 57729796874309) (lf 8486484170782192386124) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177957) (lf 138004682096720) (lf 16175177957) (lf 16175177957)) (node (lf 3309935) (lf 828743702276407316) (lf 3309935) (lf 3309935))) (node (node (lf 95119232770189) (lf 9371999930721760002100) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 126459138850916) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 738665112659066888) (lf 2007269) (lf 2007269)) (node (lf 963856087935844376) (lf 738675008263716890) (lf 963856087935844376) (lf 963856087935844376))))) (node (node (node (node (lf 1220749) (lf 1080962874132037656) (lf 7969732118148251156512) (lf 1220749)) (node (lf 7449468971) (lf 1116992771199598646) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 8855491124144743727206) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 7969786148149640167432) (lf 2056411) (lf 2056411))) (node (node (lf 46730922074131) (lf 8412526031313100505116) (lf 855774093852000292) (lf 46730922074131)) (node (lf 35737953558581) (lf 125356808634426) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 693631315408535564) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 8634112140179386712092) (lf 96762392526896) (lf 88521223397525)) (node (lf 4362592305) (lf 1144040757645852736) (lf 4362592305) (lf 4362592305)) (node (lf 15973802150) (lf 138000118644778) (lf 15973802150) (lf 15973802150)) (node (lf 3244369) (lf 6493929535256949604372) (lf 3244369) (lf 3244369))) (node (node (lf 3825606695) (lf 837768491032854580) (lf 3825606695) (lf 3825606695)) (node (lf 99739700883462732043010058) (lf 128657088397396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 6124985639985762959368) (lf 140203907735783) (lf 140203907735783)) (node (lf 119852807421963) (lf 7010483406417541988374) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 13422952585) (lf 117653516058648) (lf 828750299346173984) (lf 13422952585)) (node (lf 1466419) (lf 9150548930943806783542) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 134699301781512) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 882780300735184904) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 102265050841116) (lf 6789167522324991524902) (lf 84022336846697872777953286)) (node (lf 8120705081) (lf 9372062984415078187066) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418639) (lf 137999044624410) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375405) (lf 6789140486433576091660) (lf 3375405) (lf 3375405))) (node (node (lf 8117414155484147122316) (lf 9371765739143089799212) (lf 972878680487936056) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 8486484168583169130568) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032805) (lf 1130525564609478712) (lf 8121032805) (lf 8121032805)) (node (lf 3490139) (lf 6125039689778361270292) (lf 3490139) (lf 3490139))) (node (node (lf 10920940896786848202788) (lf 112162266251316) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 42336231399437) (lf 9150566962934502342742) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 7453160220494521352200) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080966172666970123) (lf 7010555464011580047382) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 112711552868493) (lf 14227767320) (lf 972865487422292000) (lf 112711552868493)) (node (lf 101716973740181) (lf 918836583665762362) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251))) (node (node (lf 31337759285257) (lf 8043681221830785957916) (lf 8781478932684030279718) (lf 31337759285257)) (node (lf 105015911211163) (lf 1144026463994478656) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 1130534359092019232) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 765688907164893196) (lf 3391803) (lf 3391803))) (node (node (lf 10625612834976808763408) (lf 109962706092076) (lf 999903577860980798) (lf 10625612834976808763408)) (node (lf 1646665) (lf 8855491107652069310536) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 16844980294) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424615) (lf 6789149498030877360148) (lf 3424615) (lf 3424615))) (node (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 131956025983066) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 7969714090555602108424) (lf 2056437) (lf 2056437)) (node (lf 15704342539) (lf 6125039693076896153626) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 3288473609) (lf 1035953265466703896) (lf 765702103586127908) (lf 3288473609)) (node (lf 93696104730989123407757334) (lf 8855355991966666555450) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 1130488178797658132) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211535) (lf 7010438364923710062604) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957988797898440714) (lf 117658213859356) (lf 8191183124523274141738) (lf 85232590957988797898440714)) (node (lf 69823350956091) (lf 1035947767908483136) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 1130496976098770982) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 855760901994168332) (lf 3162439) (lf 3162439))) (node (node (lf 15369412773) (lf 125355869110316) (lf 130849266335814) (lf 15369412773)) (node (lf 57729259970569) (lf 128656551526476) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 5460866824533992112136) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 7969849205141493235732) (lf 3424627) (lf 3424627))) (node (node (lf 97318390243469) (lf 7822257256844736544822) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 139653278580836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479)) (node (lf 1053928081825431576) (lf 6494019610548032061466) (lf 1053928081825431576) (lf 1053928081825431576))))) (node (node (node (node (lf 1613973) (lf 12214255640) (lf 6789149504627947126816) (lf 1613973)) (node (lf 1450033) (lf 9371846809433940754486) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1130480481410842632) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056381) (lf 7969822176946659196936) (lf 2056381) (lf 2056381))) (node (node (lf 46732801187861) (lf 9150395794262824747036) (lf 882795691616272420) (lf 46732801187861)) (node (lf 4362543159) (lf 136351925076026) (lf 4362543159) (lf 4362543159)) (node (lf 9224362949183415074970) (lf 1130514567211335702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 6272613637970259607564) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 810742495222071340) (lf 972874283515314224) (lf 86322065875085)) (node (lf 11806208975238511067168) (lf 1117024657037197376) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731273498697) (lf 138000521019440) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 7969669061156398088212) (lf 3391829) (lf 3391829))) (node (node (lf 7046897703) (lf 918833285130879028) (lf 7046897703) (lf 7046897703)) (node (lf 120410416455883) (lf 8486529211176512684116) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994831) (lf 7231790284410349322248) (lf 131407411994831) (lf 131407411994831)) (node (lf 837764092583575563) (lf 6125057705276382412822) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 614411) (lf 126450682822680) (lf 855771897110446112) (lf 614411)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 137997836746760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204511576254) (lf 74773770584072) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1753239) (lf 900805692213428252) (lf 792724798580326438) (lf 1753239)) (node (lf 136351858475188) (lf 981894675969933376) (lf 136351858475188) (lf 136351858475188)) (node (lf 12913288357382309134366) (lf 137999044902938) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522861) (lf 738667311682322444) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 102266124582956) (lf 909828286778523704) (lf 4228128799)) (node (lf 15369576645) (lf 126457259802696) (lf 15369576645) (lf 15369576645)) (node (lf 7584161865) (lf 1130514569895690302) (lf 7584161865) (lf 7584161865)) (node (lf 3277151) (lf 7231844334202947633172) (lf 3277151) (lf 3277151))) (node (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 128657222615126) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186156) (lf 5903651732698609958920) (lf 16175186156) (lf 16175186156)) (node (lf 524299) (lf 7453313350578433622038) (lf 524299) (lf 524299)))) (node (node (node (lf 112711552966797) (lf 1080980466318344216) (lf 7231871364596804927524) (lf 112711552966797)) (node (lf 103915996881045) (lf 12482773050) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882073) (lf 1103483073171226636) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 8633977032190565351452) (lf 882796793409601574) (lf 48930482233353)) (node (lf 9224227824150619963546) (lf 1035944469373550656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15772459235) (lf 1103486373316771876) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 7010555458514021908492) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 116559775957036) (lf 107759119417412) (lf 2617548835)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498218) (lf 138004682096710) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3309929) (lf 6494019607249497178132) (lf 3309929) (lf 3309929))) (node (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8634112174264247173210) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 6493992579054663139336) (lf 2056419) (lf 2056419)) (node (lf 1080989262411497483) (lf 7231844337501482516506) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 5436219409) (lf 1117021358502264856) (lf 792723699739787300) (lf 5436219409)) (node (lf 105015777091751) (lf 9371900854828492554298) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1130496974890811412) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 5903651734897633214476) (lf 3326223) (lf 3326223))) (node (node (lf 14631010459) (lf 8634058096983858167836) (lf 972870984980430890) (lf 14631010459)) (node (lf 96114251527134608856825886) (lf 15435874368) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 1130514568285077542) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 909804095509413900) (lf 3293511) (lf 3293511))) (node (node (lf 3691372583) (lf 139649520484396) (lf 130849266532422) (lf 3691372583)) (node (lf 57730333745161) (lf 9150611993433217990732) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929895) (lf 6124949611188743929864) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 882786896194338836) (lf 3252619) (lf 3252619))) (node (node (lf 6936768500368374268044) (lf 8486340043499488362550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 139653412798566) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7453232278088559411208) (lf 7986798679) (lf 7986798679)) (node (lf 810742494416699416) (lf 765696603746287642) (lf 810742494416699416) (lf 810742494416699416)))))) (node (node (node (node (node (lf 548883) (lf 98960341893144) (lf 828747000811290650) (lf 548883)) (node (lf 8707709976289488437388) (lf 963870381587300406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 139654083887216) (lf 14698602707) (lf 14698602707)) (node (lf 8120901689) (lf 7453250292487068925960) (lf 8120901689) (lf 8120901689))) (node (node (lf 11879456905) (lf 7527046286976412385308) (lf 828752496087728164) (lf 11879456905)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 134700107169812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 7010456379322219577356) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 131951865233436) (lf 855780690921766960) (lf 18143888236565)) (node (lf 139650796044470) (lf 1035953265466703936) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798918) (lf 1130500274902138922) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 8191264172823892541452) (lf 3375437) (lf 3375437))) (node (node (lf 1884327) (lf 9371999926323713490988) (lf 122052770775120) (lf 1884327)) (node (lf 118760746287240) (lf 9372026965513663807564) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438324327) (lf 7453115184498247565320) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 999880487445594132) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 981886979388424216) (lf 792721502327144480) (lf 319495)) (node (lf 7583834161) (lf 8412670160794827784246) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941693) (lf 7969849198544423469064) (lf 1941693) (lf 1941693))) (node (node (lf 117110136348821) (lf 8412535038512355262492) (lf 90166933372964) (lf 117110136348821)) (node (lf 66524279136281) (lf 9150620990736868098106) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832804045) (lf 1103472078994309146) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 7453205258689818394636) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 8855247897879028072492) (lf 7453367412465659838520) (lf 88521223348365)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 1130507972423172152) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 7010456383720266088468) (lf 3359063) (lf 3359063))) (node (node (lf 3825508361) (lf 1080962874132135988) (lf 3825508361) (lf 3825508361)) (node (lf 128656686547147) (lf 9150621005030519259220) (lf 128656686547147) (lf 128656686547147)) (node (lf 1144046262788341966) (lf 5903633718300100444168) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 1026915279751708683) (lf 6272640665065582018582) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 9887797121270329483274) (lf 981894675969933336) (lf 909815090625691680) (lf 9887797121270329483274)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 122060287959250) (lf 1103463281961631756) (lf 122060287959250) (lf 122060287959250)) (node (lf 991345) (lf 999873890375827464) (lf 991345) (lf 991345))) (node (node (lf 31337759301653) (lf 1026906483658850332) (lf 7231952430489609371686) (lf 31337759301653)) (node (lf 34638576050203) (lf 1080973869248479296) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177982670) (lf 1103483074513403936) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473717) (lf 747674508655378444) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 963864884029161516) (lf 882809985267433534) (lf 4228112407)) (node (lf 1026937276964864197) (lf 8486529204579442917448) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1630363545429098570) (lf 138001863196740) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391845) (lf 6125057704176870785044) (lf 3391845) (lf 3391845))) (node (node (lf 90068884532267569981440010) (lf 8855392017465150701620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464516) (lf 8855473100950141190230) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974947) (lf 6125039683181291503624) (lf 974947) (lf 974947)) (node (lf 1053954470104891403) (lf 7453367393773962166294) (lf 1053954470104891403) (lf 1053954470104891403)))) (node (node (node (lf 1687696) (lf 14630469656) (lf 747687705076613156) (lf 1687696)) (node (lf 9002857885867424645268) (lf 1116994970222854202) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 1130514566540247052) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178765) (lf 7969660049559096819724) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8043735265026314502172) (lf 1071947978161913894) (lf 1269787)) (node (lf 12685107357) (lf 1035945568885194816) (lf 12685107357) (lf 12685107357)) (node (lf 1603338648727339076) (lf 1103492970386636836) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440961) (lf 7231952416195958210572) (lf 3440961) (lf 3440961))) (node (node (lf 3557138469) (lf 8043744281021662281772) (lf 999906876395864132) (lf 3557138469)) (node (lf 48933166964745) (lf 117661435084876) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 138003608223824) (lf 15906726117) (lf 15906726117)) (node (lf 3506539) (lf 7010591491709087449108) (lf 3506539) (lf 3506539))) (node (node (lf 1351106279510409228) (lf 9371972909123995729972) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 9371999951612480929882) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 738665111048454152) (lf 1728691) (lf 1728691)) (node (lf 85766202163224) (lf 6125057707475405668378) (lf 85766202163224) (lf 85766202163224))))) (node (node (node (node (lf 1220745) (lf 1026919677798285336) (lf 6125057710773940551712) (lf 1220745)) (node (lf 7449485359) (lf 1035927976698970166) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 9371981942711529554020) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 7231916385199915925512) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 828752498369429540) (lf 1812111379)) (node (lf 828762948696850582) (lf 8855419042361449857082) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066955) (lf 1130488178931875862) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 693631313797922828) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635348) (lf 8634103132980131954716) (lf 7453367408067613327408) (lf 1279039888305635348)) (node (lf 35738356228145) (lf 1053968763756265536) (lf 35738356228145) (lf 35738356228145)) (node (lf 15973802210) (lf 1130514568553513002) (lf 15973802210) (lf 15973802210)) (node (lf 3539277) (lf 972854492306014220) (lf 3539277) (lf 3539277))) (node (node (lf 3825524773) (lf 7822239241346715402292) (lf 3825524773) (lf 3825524773)) (node (lf 58829979623499) (lf 9150566961834990714964) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 5682263782215928414216) (lf 132507192090855) (lf 132507192090855)) (node (lf 3383707) (lf 6125039690877872898070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899151881) (lf 1144016568389681176) (lf 7453313356075991760928) (lf 4899151881)) (node (lf 16107577516) (lf 8043744286519220420662) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834291348) (lf 1130504670667014152) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523735135) (lf 7453367386077380771848) (lf 8523735135) (lf 8523735135))) (node (node (lf 30238247673875) (lf 837755296893321244) (lf 972867686445547556) (lf 30238247673875)) (node (lf 8120639541) (lf 9371999934020294885434) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 6125057699778824273932) (lf 3195179) (lf 3195179))) (node (node (lf 8117288054694580748428) (lf 819749694476828716) (lf 882806689014251576) (lf 8117288054694580748428)) (node (lf 11953868503918762827842) (lf 9150539933640156676168) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 62129454227529) (lf 1130514569493037112) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391835) (lf 7969687075554907602964) (lf 3391835) (lf 3391835))) (node (node (lf 7046897713) (lf 8412616116499787612212) (lf 7046897713) (lf 7046897713)) (node (lf 1679437) (lf 8486484176279750525014) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 6789077433839769534472) (lf 62129856913457) (lf 62129856913457)) (node (lf 12214255627) (lf 7453232285785140805654) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 13758505101) (lf 1026932871938015256) (lf 7969903254934091546656) (lf 13758505101)) (node (lf 1387137825643986964) (lf 9371999931821271629878) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060220809366) (lf 1103469879031496716) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 1144000075715313692) (lf 7969822193439333613606) (lf 18143619751945)) (node (lf 105016045559963) (lf 1026932871938015296) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088654) (lf 1130514567882424352) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3408183) (lf 6494019602851450667020) (lf 3408183) (lf 3408183))) (node (node (lf 35736342749213) (lf 1053936877918748716) (lf 104460584534078) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245291) (lf 1130534361507938372) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539301) (lf 738671708118220820) (lf 3539301) (lf 3539301))) (node (node (lf 128655344107691) (lf 8634040095779488186420) (lf 128655344107691) (lf 128655344107691)) (node (lf 8707854107422429315212) (lf 125358956118106) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059)) (node (lf 14630469643) (lf 82470352060438) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 3288473613) (lf 16107044888) (lf 7010528450110397169700) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 9371846811632964010042) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018962530504) (lf 1130525561656688652) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293453) (lf 5903633720499123699724) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 8634031075386093895708) (lf 7969786166841337839658) (lf 85231410240267290920763402)) (node (lf 851282596235411612) (lf 1144031961552699456) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1603338648727093284) (lf 1103500666968145956) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195205) (lf 8191183108030599725068) (lf 3195205) (lf 3195205))) (node (node (lf 12148121765) (lf 8486484153190006341676) (lf 118753162035270) (lf 12148121765)) (node (lf 44535120437257) (lf 9150566957436944203852) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177933) (lf 138003608305758) (lf 16175177933) (lf 16175177933)) (node (lf 3482023) (lf 8781478922788425629716) (lf 3482023) (lf 3482023))) (node (node (lf 130303739125925) (lf 9150666023434607001652) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783569098) (lf 128658162139236) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007253) (lf 8781388844198808289288) (lf 2007253) (lf 2007253)) (node (lf 10469212184) (lf 6272640667264605274138) (lf 10469212184) (lf 10469212184))))) (node (node (node (node (lf 1351821) (lf 1116991671687872536) (lf 738678306798600224) (lf 1351821)) (node (lf 4228243495) (lf 1144014369366474806) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 9150639029324633423974) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056379) (lf 792708308187611144) (lf 2056379) (lf 2056379))) (node (node (lf 29139004497941) (lf 8486313007608072929308) (lf 855774094523088932) (lf 29139004497941)) (node (lf 3825655861) (lf 126456320278586) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675210) (lf 1103483073842315286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 8781343810401557757964) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 96764003139632) (lf 88521223397517)) (node (lf 4362592289) (lf 1080992560946430016) (lf 4362592289) (lf 4362592289)) (node (lf 130857387704486) (lf 1130534359763107882) (lf 130857387704486) (lf 130857387704486)) (node (lf 3260753) (lf 6789077440436839301140) (lf 3260753) (lf 3260753))) (node (node (lf 3288653833) (lf 102266661453876) (lf 3288653833) (lf 3288653833)) (node (lf 99740291179273090748661770) (lf 131955623329876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 6493920521460625080328) (lf 132507192058063) (lf 132507192058063)) (node (lf 196619) (lf 720658409120333846) (lf 196619) (lf 196619)))) (node (node (node (lf 106507) (lf 119852807749656) (lf 7231979448788838760480) (lf 106507)) (node (lf 3691421747) (lf 9371909859828724056118) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 137997836664840) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 74772159971336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 8633913981795782049820) (lf 765703203097755686) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 918844280247222336) (lf 8120639513) (lf 8120639513)) (node (lf 12913288357382577635406) (lf 1130514567479771162) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3440941) (lf 7010501415318493364236) (lf 3440941) (lf 3440941))) (node (node (lf 8117414157133615890572) (lf 837764092986343468) (lf 101162049650744) (lf 8117414157133615890572)) (node (lf 13758963909) (lf 8855419050058031251528) (lf 13758963909) (lf 13758963909)) (node (lf 7047258185) (lf 134702523285560) (lf 7047258185) (lf 7047258185)) (node (lf 3539291) (lf 6493974571253223391252) (lf 3539291) (lf 3539291))) (node (node (lf 10920940896786177097736) (lf 8412634130898297126964) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535388872717) (lf 9371927891819419615318) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 675614716265152520) (lf 62129454063665) (lf 62129454063665)) (node (lf 109955995140107) (lf 7453277321781414592534) (lf 109955995140107) (lf 109955995140107)))) (node (node (node (lf 11611119757) (lf 1026937269984591896) (lf 6494001601647080685604) (lf 11611119757)) (node (lf 103916265447589) (lf 954865381221597242) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603545) (lf 1130494775330652172) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 109961632350236) (lf 7231979452087373643814) (lf 48929945329673)) (node (lf 102816351084699) (lf 963886874261880896) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 1103475378200330276) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955))) (node (node (lf 10805805200) (lf 8043699245025388494892) (lf 107757508804676) (lf 10805805200)) (node (lf 44535120453701) (lf 9150639012831959007304) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 138003608223814) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457383) (lf 7010510426915794632724) (lf 3457383) (lf 3457383))) (node (node (lf 26941055131685) (lf 126455917625396) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 136354072559706) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 720650714149552136) (lf 2007267) (lf 2007267)) (node (lf 16107044875) (lf 6272613645666841002010) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 5435957257) (lf 1117018059967332376) (lf 6789194542823244169252) (lf 5435957257)) (node (lf 105015777091763) (lf 9150503897146556252218) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354006204616) (lf 1130491477332590612) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244303) (lf 7231799293808627335180) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 8634040082585348653084) (lf 93465468256298) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1117012562409111616) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 1130500274633703462) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 882782497476739084) (lf 3211591) (lf 3211591))) (node (node (lf 125356406571173) (lf 128654404042796) (lf 118754235842630) (lf 125356406571173)) (node (lf 57730333810761) (lf 131955086458956) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906480301) (lf 5682227753418909384712) (lf 15906480301) (lf 15906480301)) (node (lf 3473779) (lf 8191210134026410508308) (lf 3473779) (lf 3473779))) (node (node (lf 130304007577741) (lf 7896044233139708969014) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540220432) (lf 128658296356966) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 7010510420318724866056) (lf 8121147447) (lf 8121147447)) (node (lf 1080949679992307736) (lf 6789167515727921758234) (lf 1080949679992307736) (lf 1080949679992307736))))) (node (node (node (node (lf 1613989) (lf 1080963973643681816) (lf 7010510433512864399392) (lf 1613989)) (node (lf 3288719405) (lf 112162400469046) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237829) (lf 1130485978969063432) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 828737105206640648) (lf 2007277) (lf 2007277))) (node (node (lf 10182836931263069331474) (lf 6863008536317934354460) (lf 7453367401470543560740) (lf 10182836931263069331474)) (node (lf 35737953558553) (lf 139650460008506) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1130525562327777302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 6789122472035066576908) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 7822230229749414133804) (lf 7231979461982978293816) (lf 103914386186389)) (node (lf 4765294659) (lf 1144046255204073536) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 1130514568956166192) (lf 7047274597) (lf 7047274597)) (node (lf 3424597) (lf 675621314945531924) (lf 3424597) (lf 3424597))) (node (node (lf 7046750217) (lf 981883680853590068) (lf 7046750217) (lf 7046750217)) (node (lf 129206509478091) (lf 8634103163766457532500) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485263) (lf 666607516339306504) (lf 140203773485263) (lf 140203773485263)) (node (lf 94562295316491) (lf 6493992586751244533782) (lf 94562295316491) (lf 94562295316491)))) (node (node (node (lf 1155085) (lf 128649974513688) (lf 882793492593016864) (lf 1155085)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 1130525561388253192) (lf 122610110882003) (lf 122610110882003)) (node (lf 1148555359906676926) (lf 1071931485487415304) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14362787991) (lf 954848888547180572) (lf 792724799251415078) (lf 14362787991)) (node (lf 136351858475188) (lf 13422362688) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245099727) (lf 1130534358689366042) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309873) (lf 6272640659568023879692) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 9150422824656682041388) (lf 972878680488017976) (lf 6375612447)) (node (lf 125908377247941) (lf 128656283091016) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032777) (lf 138001460625470) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 720657308937617428) (lf 3318163) (lf 3318163))) (node (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 131955757547606) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990128) (lf 6051225685288554807304) (lf 132507124990128) (lf 132507124990128)) (node (lf 128649974513675) (lf 7231979443291280621590) (lf 128649974513675) (lf 128649974513675)))) (node (node (node (lf 918828892453732493) (lf 1117009263874179096) (lf 747687702794911780) (lf 918828892453732493)) (node (lf 9002857885867424759972) (lf 1026922976333267002) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 1130507969470382092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252200188107210772) (lf 9150485866255372320796) (lf 91264834388006) (lf 84628054252200188107210772)) (node (lf 9224218816401005428890) (lf 1053958868151468096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772475619) (lf 1130507971080994852) (lf 15772475619) (lf 15772475619)) (node (lf 3211583) (lf 7453277316283856453644) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 8412670155297269645356) (lf 972885277557784644) (lf 2885984291)) (node (lf 48933703852103) (lf 9372062992111659581512) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 138002265931850) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359083) (lf 6789167512429386874900) (lf 3359083) (lf 3359083))) (node (node (lf 11068262641749675245580) (lf 139650057355316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 8855473103149164445786) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 6789140484234552836104) (lf 2056403) (lf 2056403)) (node (lf 1080992560946429963) (lf 720660607472500762) (lf 1080992560946429963) (lf 1080992560946429963)))) (node (node (node (lf 9731940489) (lf 1144042956669141016) (lf 7969786163542802956324) (lf 9731940489)) (node (lf 105015777091735) (lf 8043744288718243676218) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1103483073708097556) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 6051225687487578062860) (lf 3195157) (lf 3195157))) (node (node (lf 119859250954395) (lf 9150566931048665137180) (lf 7010591507102250238000) (lf 119859250954395)) (node (lf 96114251527134608588390430) (lf 15704342592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616135) (lf 137999850012710) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 76971183226892) (lf 3342663) (lf 3342663))) (node (node (lf 6912598055) (lf 9150611975841031946284) (lf 972888576092667978) (lf 6912598055)) (node (lf 119310502109321) (lf 8855473095452583051340) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574827) (lf 6272523563778688778248) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 882786897804951572) (lf 3375481) (lf 3375481))) (node (node (lf 8707709976289488486564) (lf 8633913996089433210934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 131957099724906) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 747672310303211528) (lf 7986798647) (lf 7986798647)) (node (lf 954857684640038936) (lf 7453250302382673575962) (lf 954857684640038936) (lf 954857684640038936)))))) (node (node (node (node (node (lf 548899) (lf 900818886352863256) (lf 8191210137324945391642) (lf 548899)) (node (lf 3288719403) (lf 981884780365217846) (lf 3288719403) (lf 3288719403)) (node (lf 119861130461395) (lf 139654620758136) (lf 119861130461395) (lf 119861130461395)) (node (lf 13872496543862660726840) (lf 765686710423339016) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11879587985) (lf 7822194192156302082076) (lf 7453313358275015016484) (lf 11879587985)) (node (lf 105015642742935) (lf 8412697184591615311930) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 137998642053140) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 7231817308207136849932) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 136349911810076) (lf 855780691592855600) (lf 18143888236557)) (node (lf 17047216314) (lf 1053967664244621376) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563847118798886) (lf 1130507971483648042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 909804097522712588) (lf 3440973) (lf 3440973))) (node (node (lf 15436529831) (lf 9150666019036560490540) (lf 130849266532432) (lf 15436529831)) (node (lf 14497161352) (lf 117661971955796) (lf 14497161352) (lf 14497161352)) (node (lf 61030076833839) (lf 630578719991365640) (lf 61030076833839) (lf 61030076833839)) (node (lf 3187075) (lf 81370840432660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 12482723864) (lf 7010591498306157215776) (lf 581639)) (node (lf 91882494649641645491191824) (lf 8486457137089800208438) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 1130496974085505032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 8191210127429340741640) (lf 1810621) (lf 1810621))) (node (node (lf 14295670933) (lf 8633895967397272535068) (lf 8191264186018032074788) (lf 14295670933)) (node (lf 4362543157) (lf 9371981919621785370682) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 720652911562194956) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682645) (lf 9150395803058917769260) (lf 882806687403638840) (lf 121506840682645)) (node (lf 55530505183301) (lf 116561655005256) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 1103489673193881656) (lf 8121032807) (lf 8121032807)) (node (lf 3408215) (lf 7231817312605183361044) (lf 3408215) (lf 3408215))) (node (node (lf 7046897701) (lf 7822320306140008218676) (lf 7046897701) (lf 7046897701)) (node (lf 1053962173398221003) (lf 9150639019429028773972) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1144045712696983758) (lf 6051207670890045292552) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 1053936877918584843) (lf 6494001593950499291158) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 81000834017453136398098442) (lf 13422362648) (lf 87966299504672) (lf 81000834017453136398098442)) (node (lf 1387139475112869924) (lf 9150620988537844842550) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 999917878962176150) (lf 1130484879725854732) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 991297) (lf 74773770665992) (lf 991297) (lf 991297))) (node (node (lf 18143619768329) (lf 1035913683047809052) (lf 828753595599355942) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 1117002666804314176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 139652943790294) (lf 1130504672277626912) (lf 139652943790294) (lf 139652943790294)) (node (lf 3506485) (lf 7453232280287582666764) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 11543248940) (lf 882809985938522174) (lf 6375596055)) (node (lf 56630687899719) (lf 8855464086054305038408) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 134703328395332) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424613) (lf 6272631656766815633428) (lf 3424613) (lf 3424613))) (node (node (lf 129205167038635) (lf 9150539922645040398388) (lf 129205167038635) (lf 129205167038635)) (node (lf 990904631520952460) (lf 9150621006130030886998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 6493974564656153624584) (lf 974931) (lf 974931)) (node (lf 1080976068271767563) (lf 882787995705966614) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 1187857) (lf 15301640216) (lf 8781397866791225835556) (lf 1187857)) (node (lf 1499191) (lf 1144016568389730362) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 134699570298892) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 8191020978444014092300) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 116558702215196) (lf 972868785957175334) (lf 32437673631771)) (node (lf 12685058221) (lf 1053959967663112256) (lf 12685058221) (lf 12685058221)) (node (lf 1603338648727339044) (lf 1130514568150859812) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522881) (lf 7453313345080875483148) (lf 3522881) (lf 3522881))) (node (node (lf 6778363941) (lf 117659287601196) (lf 111056043720774) (lf 6778363941)) (node (lf 57729259986953) (lf 8855401037858544992332) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 16442523728) (lf 15906726093) (lf 15906726093)) (node (lf 3539307) (lf 7969822183543728963604) (lf 3539307) (lf 3539307))) (node (node (lf 97318390292645) (lf 8634112153373526245428) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9150666044325327929434) (lf 14966972619) (lf 14966972619)) (node (lf 1126034062429536434) (lf 7969732104954111623176) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 900805692213133336) (lf 6789140494130157486106) (lf 900805692213133336) (lf 900805692213133336))))) (node (node (node (node (lf 1351817) (lf 1035926877187244056) (lf 6493992592248802672672) (lf 1351817)) (node (lf 3154468903) (lf 1053942375476887606) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 9150639028225121796196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2089211) (lf 792708305905909768) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 8043591149838238384156) (lf 8781478931584518651940) (lf 1812127763)) (node (lf 855784546461073558) (lf 9150566947541339553850) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 1130491477466808342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 7969687071156861091852) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635340) (lf 8855464061865049227292) (lf 882802289357127728) (lf 1279039888305635340)) (node (lf 35738356228129) (lf 1080990361923141696) (lf 35738356228129) (lf 35738356228129)) (node (lf 130857387704486) (lf 138000118448170) (lf 130857387704486) (lf 130857387704486)) (node (lf 3178833) (lf 1071933684510949388) (lf 3178833) (lf 3178833))) (node (node (lf 2617548809) (lf 100067638165556) (lf 2617548809) (lf 2617548809)) (node (lf 58829979639883) (lf 125358553464916) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735787) (lf 5903624711100845686792) (lf 140203907735787) (lf 140203907735787)) (node (lf 94560952975371) (lf 6493974572352735019030) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 9740205143287027277830) (lf 109955995140120) (lf 828750297735561248) (lf 9740205143287027277830)) (node (lf 131953275011216) (lf 117659958689846) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 1130507969201946632) (lf 1761367) (lf 1761367)) (node (lf 8523735103) (lf 882780299124572168) (lf 8523735103) (lf 8523735103))) (node (node (lf 30238650343447) (lf 7527109337371195686940) (lf 999889284209819684) (lf 30238650343447)) (node (lf 66524279119897) (lf 9150666026733141884986) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909938767) (lf 1130504671874973722) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 6272631652368769122316) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939732) (lf 7822239236948668891180) (lf 8781532985775163473976) (lf 8117414157133615939732)) (node (lf 11953940561512800755778) (lf 117661166649416) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584161893) (lf 134702523088952) (lf 7584161893) (lf 7584161893)) (node (lf 3440987) (lf 693635713455046676) (lf 3440987) (lf 3440987))) (node (node (lf 7046832137) (lf 8633977045384704884788) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 8634058128869695373398) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 7231799291609604079624) (lf 7584211025) (lf 7584211025)) (node (lf 12482723847) (lf 747680006884605974) (lf 12482723847) (lf 12482723847)))) (node (node (node (lf 95118293082253) (lf 1117004865827602456) (lf 909815092638990368) (lf 95118293082253)) (node (lf 1387139475112755220) (lf 9372062982216054931510) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777753) (lf 1130491476795719692) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 5534689831825006821388) (lf 3318163) (lf 3318163))) (node (node (lf 31338296188949) (lf 7527172387765978988572) (lf 8191183122324250886182) (lf 31338296188949)) (node (lf 103916399648923) (lf 1080976068271767616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 137999447359520) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 6789167508031340363788) (lf 3522871) (lf 3522871))) (node (node (lf 35736342732825) (lf 1116987273641459756) (lf 104460584615998) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307900137643) (lf 138002265882694) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359079) (lf 738671709728833556) (lf 3359079) (lf 3359079))) (node (node (lf 128655344107691) (lf 119858847760436) (lf 128655344107691) (lf 128655344107691)) (node (lf 1062970472097415308) (lf 126458467762266) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 679987) (lf 720650711867850760) (lf 679987) (lf 679987)) (node (lf 15301640203) (lf 999881587628425238) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 5435957261) (lf 16643981336) (lf 7453250307880231714852) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 8043699252721969889338) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311374647496) (lf 1103512759985618956) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326221) (lf 6124994649384040972300) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 8855392004271011168284) (lf 792726999885283370) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 14630469696) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1103503965503078436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 828739304229896204) (lf 3227973) (lf 3227973))) (node (node (lf 125906229502117) (lf 8634058105779951190060) (lf 122052099571782) (lf 125906229502117)) (node (lf 57730333745221) (lf 125358016593996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177901) (lf 1130534363252768862) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 7231979442191768993812) (lf 3359091) (lf 3359091))) (node (node (lf 130303739125901) (lf 7379535399074901999670) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 131956697071716) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007221) (lf 6272640657369000624136) (lf 2007221) (lf 2007221)) (node (lf 1026906483658555416) (lf 6789149501329412243482) (lf 1026906483658555416) (lf 1026906483658555416))))) (node (node (node (node (lf 1613965) (lf 837769590141796376) (lf 6272640670563140157472) (lf 1613965)) (node (lf 7449468967) (lf 7822320307239519846454) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237843) (lf 9150666050922397696102) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056429) (lf 828737102924939272) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 8633886960198017777692) (lf 8191210142822503530532) (lf 46731190542357)) (node (lf 31339772813337) (lf 128655343566906) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 1130507970141470742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 6051252709085342334988) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638235) (lf 9150638988642703196188) (lf 909823888732012592) (lf 103914654638235)) (node (lf 35737953509409) (lf 1117021358502264896) (lf 35737953509409) (lf 35737953509409)) (node (lf 62129454243941) (lf 1103483075587145776) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 7010438369321756573716) (lf 3342673) (lf 3342673))) (node (node (lf 7046832167) (lf 8633913994989921583156) (lf 7046832167) (lf 7046832167)) (node (lf 99740291233317385855918090) (lf 136353669906516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735759) (lf 6789068426640514777096) (lf 140203907735759) (lf 140203907735759)) (node (lf 128649974185995) (lf 7969714098252183502870) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 221195) (lf 524312) (lf 7969849211738563002400) (lf 221195)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1130514566271811592) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511707358) (lf 972852292208869384) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 84023517546408279781031942) (lf 9150422815860589019164) (lf 6789194543922755797030) (lf 84023517546408279781031942)) (node (lf 136901614297269) (lf 954873077803057216) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913148743045081579550) (lf 137999044706330) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 7453223273088327909388) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 7527109346167288709164) (lf 1071957873766481976) (lf 2214846491)) (node (lf 125908377215173) (lf 9150566955237920948296) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 1130511271360757822) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162463) (lf 6789122476433113088020) (lf 3162463) (lf 3162463))) (node (node (lf 10920940896786848202760) (lf 9150503893848021368884) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1495239061920104516) (lf 125358687682646) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7583965233) (lf 7969669054559328321544) (lf 7583965233) (lf 7583965233)) (node (lf 112155286831115) (lf 792716004769005590) (lf 112155286831115) (lf 112155286831115)))) (node (node (node (lf 13758603405) (lf 1035944469373550616) (lf 6789149506826970382372) (lf 13758603405)) (node (lf 103916265447573) (lf 963872580610555962) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882121) (lf 1130496974353940492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846101) (lf 8412616103305648078876) (lf 855775194034716710) (lf 48932092846101)) (node (lf 9224227824150620029098) (lf 14227767360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913024035) (lf 1130496975964553252) (lf 6913024035) (lf 6913024035)) (node (lf 3473723) (lf 7969759128750899150860) (lf 3473723) (lf 3473723))) (node (node (lf 1319068) (lf 112161729380396) (lf 972885277557702724) (lf 1319068)) (node (lf 48933166964805) (lf 9371999941716876279880) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 16442523718) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539303) (lf 747678907372978196) (lf 3539303) (lf 3539303))) (node (node (lf 26941055131661) (lf 128654940913716) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 139652607492186) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 6125057697579801018376) (lf 2007251) (lf 2007251)) (node (lf 16643981323) (lf 6789122479731647971354) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 3288604689) (lf 1144039658134208536) (lf 7010555471708161441828) (lf 3288604689)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7453160222693544607756) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 9150548916650155622428) (lf 7969903260431649685546) (lf 120409073885339)) (node (lf 69823216705591) (lf 1144034160575987776) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074083391570215076) (lf 1130507971215212582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 882782498147827724) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 131952938975276) (lf 122052770775110) (lf 1368103)) (node (lf 48933703852041) (lf 136353133035596) (lf 48933703852041) (lf 48933703852041)) (node (lf 8855504637150434525356) (lf 5903588682303826657288) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506547) (lf 855765300040679444) (lf 3506547) (lf 3506547))) (node (node (lf 103915460010125) (lf 8043618185729653817398) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 131956831289446) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800663) (lf 7231871349203642138632) (lf 8523800663) (lf 8523800663)) (node (lf 1116978477548142616) (lf 7010528444612839030810) (lf 1116978477548142616) (lf 1116978477548142616))))) (node (node (node (node (lf 882795696851353736) (lf 1116992771199516696) (lf 747685506053357600) (lf 882795696851353736)) (node (lf 7583703087) (lf 9150503894947532996662) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 1130488177992351752) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 7231979435594699227144) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046451145187346) (lf 819740898383806492) (lf 882795692287361060) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 9150611983537613340730) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 137998776467478) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 7010483400919983849484) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 8043591158634331406380) (lf 855785088968278072) (lf 121506572230805)) (node (lf 5033730115) (lf 1144050653250650176) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 138000521101360) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 6051225691885624573972) (lf 3473749) (lf 3473749))) (node (node (lf 3825606693) (lf 12080119860) (lf 3825606693) (lf 3825606693)) (node (lf 129207314784459) (lf 9150611997831264501844) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144046262788374758) (lf 666607517010395144) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 900814488306286603) (lf 7010501420816051503126) (lf 900814488306286603) (lf 900814488306286603)))) (node (node (node (lf 42334217805837) (lf 131948912050200) (lf 7453367399271520305184) (lf 42334217805837)) (node (lf 12550840499) (lf 128655075131446) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 134699302060040) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040505) (lf 909801896888844296) (lf 1040505) (lf 1040505))) (node (node (lf 14362787991) (lf 963856087936139292) (lf 7969786164642314584102) (lf 14362787991)) (node (lf 16644513974) (lf 1026930672914726976) (lf 16644513974) (lf 16644513974)) (node (lf 140202699612375) (lf 1103472079396962336) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375413) (lf 6494001588452941152268) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 9371783753541599313964) (lf 101162049732664) (lf 2080595991)) (node (lf 14295867589) (lf 131954818023496) (lf 14295867589) (lf 14295867589)) (node (lf 108807751488355205487820872) (lf 1130525565012131902) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342687) (lf 720657309608706068) (lf 3342687) (lf 3342687))) (node (node (lf 58827831894059) (lf 8412670159695316156468) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871749) (lf 136353804124246) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990128) (lf 6272586614173472079880) (lf 132507124990128) (lf 132507124990128)) (node (lf 131948912050187) (lf 855766397941694486) (lf 131948912050187) (lf 131948912050187)))) (node (node (node (lf 647199) (lf 14362001432) (lf 7453232293481722200100) (lf 647199)) (node (lf 9002857885867424759956) (lf 1035930175722225722) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972287513) (lf 1103489670241091596) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 666609715362562060) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252196339615170568) (lf 112160655638556) (lf 91266445000742) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 1117009263874179136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128658297356515) (lf 1103489671851704356) (lf 128658297356515) (lf 128658297356515)) (node (lf 3277119) (lf 7969786150348663422988) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 8486457131592242069548) (lf 999906875724660804) (lf 2886000675)) (node (lf 57729796874311) (lf 116561923440716) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224435015574619766954) (lf 1130525565817438282) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391851) (lf 7010555462912068419604) (lf 3391851) (lf 3391851))) (node (node (lf 1351106279510458404) (lf 8634103146174271488052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 9371981937213971415130) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 7010501413119470108680) (lf 2056371) (lf 2056371)) (node (lf 774704900767711256) (lf 720660608143589402) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 10805715085) (lf 1117024657037197336) (lf 8191147092427720228900) (lf 10805715085)) (node (lf 101717107859607) (lf 117660227125306) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1103486372243030036) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 6125012663782550487052) (lf 3227925) (lf 3227925))) (node (node (lf 119859250954395) (lf 125354795368476) (lf 7969822198936891752496) (lf 119859250954395)) (node (lf 96114251522628260181950494) (lf 16107044928) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616103) (lf 1130525563401519142) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 76972793839628) (lf 3162443) (lf 3162443))) (node (node (lf 6912663591) (lf 9371972904725949218860) (lf 999910174259544138) (lf 6912663591)) (node (lf 14497161412) (lf 9150621000632472748108) (lf 14497161412) (lf 14497161412)) (node (lf 69826572574823) (lf 6493884492663606050824) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 81369229738004) (lf 3408249) (lf 3408249))) (node (node (lf 8707655931444491223180) (lf 9150422830154240180278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 136355146301546) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7969741112153366380552) (lf 7986667575) (lf 7986667575)) (node (lf 11543085080) (lf 8781415875692177211418) (lf 11543085080) (lf 11543085080)))))))
set_option maxRecDepth 524288 in
private def p34677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb14002800701ea0e440e2523ba476356c1ed8d62a51b19c4030528b86220b1449a5289a50a082c6835287858a2a1210bd287042e086467b52879a0608546a1527b8c660b1418a82fa95ef49ec030478b8c22183c2d385db0a211dc63c587710ba128e6309860f0c2a28e417882f51521281e309860f0c2a281c57b82f714b127a64f48caca50b08441038d18a507084469c52818432345293fc4fb030949f62d48230a3f70f948fd4a398c26183c30a8a3905e627da93dc67724f31da436f520f83a608aa526ca4d14c119360048061241e1932918c6110c2a48c293ad275197949de22080baa4eb0b1468a46ef8ef61bba37ec6e10df949ce308861503d207328f6d1ed24b949069208060a4230b14030921101d9469e03083f7234e19c233ec02100e20414017867d013949c668282c51a3149b6040822aa4d3184430a81e7039d49860108069008200bc925c6bd0cd1487616281c0995f16543274c738b2a14324c2c9850c8625324d1c61b0c2e184430a899783a2080a369c78b0da51ac68fb8245848a31cc358800d183d1ac6358926d19591ac61228c73001a307c35889a324c209fc4cb46b1a3ea1ac464680c710b2328a4f5c7170dc219ba4cbccaf036232ea358ccb10c1e184430a89968cdb1ac439e866c93d3329c43ec08103e608aa414c25905810916048861b0ba6177c414824504be27a2122c245194e21f40078c1e90fb4984307861113d621f4321883c90b3021c0ac48298c224874657882910b2307a90ec2a7055620f2414c24524c20a4441489eb8186323413f89a39952067465d48298c1e184430a887d105220f4476c2f324950916930860f0c2218544768245195e216460f818f1952487413f8cb1191a030c4cbc87d10520bcc41e4859812218642e986110bba48f442c8011085523b62e9861b0122177c0b0826324c2183c3088615132e27ac4d189e905e632c413d8ca9032232ea408c8591022270c04b889690b3216404a809911d9216642c809b0fe527a665785d30c22204415a860b13d149869348a4d24c149be36286a98eda1aa2936c1af197549ae0d18cbaa4d3183c30a830524c91cb63c5872ca4cf190c6005265a3ee32c238dc78b0e35497e11b8248a35b08dc1644a4d8c221854526925f23594986308861524c1498e2d98aa8a4c32984526c60f0c22293417882f7163129363078611149a0bcc507525f85ea27f292ec237048d19f633e87890cb9496e6558543196946968d28c1ea4b3183c30b861107d6493263ac3eb0991311e63a9259188e041462552598216041c6394c7598ea328c0848c4ea4af03a4925524d8b86168a925c2372499323e9258c8d026e323a629d25718a6315a92bc1db03ae335a92ad1f72479494e0058c4ea4a31a8435ec77b0cbd02de01180610d7a02da927c07b00c1493612391e505911b463c686d0982713f4609524b827204fc6514c5383aa314a924ccfb0a06353a333c7890ccd491e27392078ba2481c3a15245826e041c921c0610086490633887870cc948fe30a86110c1e2a9c2be8aa0a47b186c30c800b001a04ca91dc3df07c6353a328c6fd00c2194433d52398cea018291bc061069a19d491ac77b0ded48ce012802719f148c60e88d04844f089c1ec8c3aa45f10bc26346858ef61a12912c6110c1e2c7458a8585161d1af6342877b0ce9193e2ed850c844f08349128c3b00c216cc33c82270c9e1af2916c13f02863272915c5db245314340c25227806e00e4655522580f601cc61d46818f0e1a02911c27b03051a563b48694a443185490fc61103a1487630a860f04f60c1290dc115241548663c48692a42f16d46b852158f0e1bca909c70f07e14846349920f8f1219ca906c3e70991482e30a861301f948263c4867ca40f1e343b7475f8f161d7a902c27d0171480e309860f0991480630a860f04fa0c128ffc105020e47f6645801318e147ee1f08d5aa3f3185c2ed85d3001e004427b51f78c2a184c08051f58c2a183c18346398b2618e2367c5ed0662129421246578cae1b3a8f2d1e50da118362f684670c1947ce2f4846b0c1147c602883cea3df03a408651ed8efe1b063c586c0a3d717bc11e825ea3d305fc80c51e78bd2100423380a5084d1b2e3c686caa3cb1e3435f51e387fa10428f0c0b104dd1dce3b985d0a3bf1a6438ec7810e391cae395878d0d2d477630786388d1b17a430546558caa1a3232cc6590e5611ea399c47d05921b6639987410db1476e38c91d98f1a1caa8ebc087045547562f486088ca71ca423d86530e5d474e23e91d18ba21cbc3c087728e4b1e3439251cf8c2a072c16d51cd8d321b0e3c086c2a39702c421d51c98ace12841cf83c4a38f17e417a826ca38b11448e1c3fb081d47060e591bca37f46fc721835f1c6d46fe8dd8e4706c638d216ec61505c60b728dec61505b946ee1ba835d1c751be637c86878ed21a1a8dcc2e1047e09728dbc3e7075546d62dd91b387d601928d8c08302a91cde3c38736a35f17a430651ad8c1e184430a8aaca357021c11851a98de6469e3c3870ea34b30dc23c8c3ca34715d42ee85d7234312a41758628a33f12a4314519d871a15228cdc77f0e8b1e2c3a25199871a12028cbc5e1232b060c2885193972a114c5de519184760bc4163518f87fe11ea8c6cae308ae2af28c5c17f053606ca8c4c3ef16ed) (ReplayFast.packedGroup 6 0x65467952c3800e4b0a964c3210762010c334877b0dee4b22003c2fb0c26183c26482fb07ce001a3b5cd5d1ad6150c3b552e398d249cc6874007800e01d4034807305f64b646ae8d1f18d249cc9488d0e8ed7176c30886150ed633f2003c2fb0c26183c9068006a4770db41f8400785f6184c307923b000d4b861888a60a5bb184c307923b87a21322003d23b000e4b749488d4ea5bb001c96e4d598c1e18446a985a30b520fdc1bc8d58a5bb184c17d860f09922ac61f58d5a800f0bec309860f099248ec10880370282008403086730f121ab496e92910af219d43bd86f7058a183c30b86151aba0d8400381c103a64b7c68e85bf0b6618bc55852df80c608aa96ec2fb0c26183c96e8c751ac54b7691d8211006e050401080610cea1dec37b86730f121ab434982fb251e4b24309860f09924b661f58d6aa5930084309860f25b148ee17d923b0c26183c906523b85f60c4c91d92c90432050417d80370042018433a877b0dee48846868d0b25b7488401086130c1e0c8468792d986c24b4e917834aa5a3086401b81410042018433a877b0dee34346798d0b0a06352468752c985f60c4c965528187a6354a926c20b042a33d2696c60f0c2e184492643138c26183c63a42fb9a5a0bec18986798cf234840d78d6c8cf3184c30883ab00c619e23b5c5150dbf140c550431385f6357c9648d2d05f635bc91092911a210bee69683130ed64a0417d92d91a5a47ec3b5831325020bec36f8d42a58f15ec1fb46df806e050c109860f0c2a1b7c95ac3071a791b7e969802100c219c43c3870f06c216bc1fb42fb828600dc16282fb00ea35ac319860f0c2a00ac41642fb842247ec01080610ce219dc3c387690e1e1b7c96392d10c660bec95a860f0c2e18542df92db1a3d4ad630786110c2a184c8fd86170b7e2ac42d98d1b06c24ad296dc22515614b1e8fd802100c219dc3b486df258e18cc17f826703054b1e8fd8d5b1ad6008403086710f0e1c3c3098611258e16a41d592d580c608c2680c4fd1a014a0694092d525b301d496bd1f51a794b5669691fb006e050c3b592811a86084c01080610cea1dec35286710f0e1c3c18992d50c1e185496792c4a5ab354c10980210c1e185467e8d3d02be140c185826703014b4e3078615258b0c1c69c52819a5a0c4c2ed85150ed6050c01b860f0c2a0b1410892d30c662a9c962807525014b1631991fb0042018433886770f0e1da438786df05fe18cc30786150bb6145455391fb25aa140c9628cfca5ab05fc67c52c58c1e184430a8aad0af64b12969d2d100ea35aa968c21123f6008403086710f0e1c3c6ad91fb1ad64b3e1b092cd8c26184495ac3f1075a0ea23b5c60f0c2a1dac95a528199fa140c6a94d43a3ea350a3b5cd2d259e162c96646798c2e16ec118458ba442343c8fd80370286008494080610cf21cf43b58d150c6649fc2d7858aa59f01cc03480751a1e347c9398c68a59b34b43088615259607443198d2d23f600dc0a182ef042e008403086790e7a1dac6858cf30a06162c2d78d0ea597184430a81d11a2949ee6b185db0c1e185428a9249154d0c4e23c8d5d00ea34b46b191fb028600dc01092cb2442343410980610cee1da436f860f0c2a4adc1098143058a18cc93d82fb199a019404383131a394b2e1f68d2d8c2618449568d2ca59347d469f4d4987a600841908d48a57b183c30885a709f60f4c03a80370042084403086730cea1e243bd86930d5a1bdc9478d55257300846a4c361069934b66968d5f1aca183c30a92bd1a5a35541b0832107a601d401b80210c1e18440a092211a22084403086710cea1e1c3bd870f0dee0d3427d859f0b520fcc1d783b11a92005c63652b38c2a0742957c70f07e534b630986111a5a0eac30792af257134b695992af08f218542ee83e91a9e34b42268c9d086e29fa961c60f0c2a4ad691083071a0d4abe3098611255a4abc10892c308f2050c95980370042183c3088c9d1aba023c03a83d700c219c433986750f0e1e243bd870f0d261ab437b80ed259235741eb807500c6353c1b08007256a0702945c1d725154b0e95986130c224abc10892ad08f2050c01b80210c1e18446ae807507ae018433887870e1e4b0c964c5a30b52353c963c3d700ea4b161b083f6a58700dc23c8d5d00ea050c01083d700c219d43bd86f70ce61e2435686930ce21e1c38780631a9e0d8400381c1256a03b4002834b258310bc05d40078042001c0af834d24fe33ea95ac1030c32185c0e992b500ba4afe00b83c4a56b35741eb8c65007e0fc2959d2b30c1e185495a92bd860e34fa95cc47925714ace30892b30c264ab2959d2b308f24aee30792b98c2a4ade1838d3aa56b184430a82c5240307446884d2d8c1e185469d9201061634b4143819919f54ace16292aea56301fc03252af88f2184c30892ab255b0fa41d552ab8c2218540e88d0c94fb10dc53e52a98c6612e2953cc991a1634e404782c501e94a968ff8cd28cf719ec0305291858a183c30886152521327664e847919354a0e94192211a154a8694092a0a54735541eb8d52a543341c1098d42a53f0eb41d3529d8042031c05a529b8042018433a877b0dee0d6c18e927f0699483e90781c0a5331ac492d8cbca52f150c1cc528184224a0294ad227195632dc10891a6a5271af438952918a8618bc556528f8422)) (q (ReplayFast.packedGroup 6 0x322c950806119c719cc3c487012442184c30784c90cf3001c01b8d6f1a2219e43818d5e991748849018d3f0c26184468892bd0756357a47dc0e72442001c01b80210c26184447d92a100c219cc3c48701176a341c6a18703075634ea5dac6770ed21cec00392a9250d23ee1b080e72442001c01b80210c1e18442d185a9037e469a073c60f0c2a0c1c073470386424a5a32fc6130c2a2a122c5c5dd089a184c64984371755039e0738d392442338c07380070c26183c30b86110c2a356c68582c515162a442be85bb1519039e67183492442001c01b80210c26184430a83610b16050409f8c8f17be341c6a18c9707ce34ec190854324e62a2c38180e70ef64b2447d865f18ba04946738c811a4a034c017458ba442338c9508007006e0084030858b0ce61e243808bb51a7e350c1f38d3b064249ca5dad22119c64a8401b802100c219cc3c486ad0d26162c0318007175e0b1407a8003241d2ebe9108d1107ce19d43bd86f724424b6c686458b86c2338c1a48007006e008403086750ef61bdc2c58d43175e339c692927f0042018433a877b0dee4ae40d2831d19ba007469b4baf895a184c30786110bba113464b8437175e0d3c2c28bb48b1700dc01080610ce61e243498349000e184c30786150b160b14548929b01ea18cc6a6808d0036322a2c5c58b0691339e13f818299c7488400386130c1e18541f58bdf05f22f9669c8d0b18c235525efc141028634fa17cc3e92442001c01b802117be01840dfc6130c1e184430a8a8517ae2f440df82f91a0d2f7e1b0860f0c220bee33887870e1e0bec1f6c4fb0b3e16a41fb42fb8cea1dec37b86730f121a4c6a492b905f634ea1a4c60f0c2a0c1c1a4439787a20f5490192d286930d2469e80070c26183c1cb83d109920f441f691fb1ade0f8c5f243ed87a21e2a1cbc3970692480c00386130bb6183c30a83eb25b2354c67e85150a062a245ef82f315e50e5e1a48cfd072e1e2c00386130bb6183c30886150a2a2f94671850317b62a245ef82c50c6615f468892c717b90e5e1cb83ed000e184c2ed860f0a2a339c67f8d030c6634045ef4ce7800e184c30786110c2a338c2818a8917be0b14319920099c7001c309860f0c2a35bc9658c61858a18c4548439782820d2401b802107d2357467e8d530642085403086750ef61bdc1cb834d06ce35a21cbc5011ad10d261a492dd072e33dc1a486130c1e1324003803707d60f9c69c8d431a76140c1908d4924e62ac637a8aa98f121c021cbc39707a20f541ec878b1ab50e5e1a486130c1e13240a08349006e00841f583e7042e018433a877b0dee0e5c67c8aa919f50e5e01b81410042018433987890e0219c43c3866507ce001c308861519c60d845588d4f1a8a0e5c2a18c6099c700dc0a0802100c219cc3c487010d5a1a4c1f585db0a2a0f9c0038ce71a9e3514671839299cf00dc0a0802100c219d43bd86f70ce61e2434980070c26185467382c501ea2a24002808f0a060d2c9608ca099cf00dc0a0802100c219d43bd86f725964b4428192691a92063c6734349869235c469c52d387ae35526b8cd710692001c3c58be4a59b021c0324be58c26176c30786110c2a35546ad85150c662f7c5488be50af60b145f48d0b258f184430a81cd258b08a40324155810e05526b8c3491ae234e2939d2970726341c1d8927318b935c61a48007004235c41f6c0070c26183c30a8d5519f2356c3198a91058a0fb26b8c14107a200dc308861507d2353c67c821500c219c433987870f12199434986ad0e0235141c9928f18c3342c93981cd18c2074c0224d45875e0ec46a2801718c1338e0a08037251e0fb6685818f24d2338a1a4c007006e008430985db0c1e18441ea836107da1e2c10b8515069234fc67b8d4302864b121a4c3ed0f16085c1ea8037004205041a48060993f14046b8434980420f541b0878b0cea1dec37b8c9f0ce61e2438086710f0e1c3c2ed85150c26184494383ab06c20f54003803706924ae492492c707314a1e00386130c2a4a1c9654349800e184c1a48bce993f0d2c1a78321256e49246b143ed86c20f5400380370042184c2ed860f0c220fb469f8cf70286327c6a182170a2a4b16281806117be2f6c338857d256b1e1c955c70f07ed327e1ea8007006e00841f48d3b0642193c6a485011a81193e37a86f70f121dec3808675072601841d8820f18ba49cc68343ed87aa00dc01081410c9e085c1f68c9180c219c43c3870f06c20f549664c5580c60562327c3e902820f5400380370042186430986170c9e01841088215255633cc93983cb18aa0ec45b4464f87d20d841ea80210ce619d43c4877b0d261bdc17d834b257210bc05d864f0a0233fc21b8c908c9f35b421b8c9e85f705040038037000a0c8407a82c52555001e3078615000e0bec03a92b485f70bec309860f0c9e1322961c321256e3572647c0e50c1e185409b8c8f19924aee143830aa56f184c30883aa8c9f183c30a8007258a183c30a80070c9e4ad291fcd1d032a33ea556c6750ef61bdc554c361004248fa327c00705f60f9c95d92b7000e0bec1f58d432586183c30b86110c2a150c556864f154215fc2dd8aa8a56f0bec1f380070c1e185495b83d1006e001c17d83eb1a864b0c109802101d6018433a877b0dee0d8491fc6130c1e0c849694aa38c2a48fc55152e59a0a) (ReplayFast.packedGroup 6 0x489c6608d0d1a2a0f7c6798025041e091403080791a1d091668a83df19e600940038c270cea1dec37b8d0b06422094687834d06aa09121fac78b1a1a343c1e98cf3004a001c613820f244e0fac1fa806100de002c62b43f59a1a342c1908cab1a2211e41e98007184e489c33987890e020e4c1d7824580223422107c2450422083c67b4245955a341a0c0d23307d60f44031922700c219c43c3870f0ca2060413386b1048a32c465a8cb7072e0e3493e83f48d630f4491980610ce61e2435686930ce21e1c38783eb00c608c411585a903a61ac41628d3d1a723504352c35f07ed06061e8923300c219d43bd86a511f632a4659815f1546060247dc3d12466018433a877b0d4a19cc3c486ad0d2648cc1f580630456074c35882c519ee34e46a0815f0a020602358c1c10006057c07a8cfb08f233fa328c6770ed21cec1e88d0d1956344423c92c1096d01ce1f5878a800f47d4003807324c90d261ed8d3880e7194400386130c1e0d2491086b1140e01cc906870280e7184c003861511f6001c01091f7195a489c65e807307c6018433887870e1e001c65e83e3195a01cc9678cb6940f0fa469649f787d24ada4f4c9e919410d261a491f7244227da1a4c3490ca234b21a4c6510c26185408083488d634a149448d048693001c1f58703151a0f44010860f0c2232b465a8cb71966082c01d834906c2018427d86710b3e1e1c2d492aa8ca3001c93286510c261844358922123ee0eac4fbc00725311ac63588007140d1ac64fb86510c26185408086b093d3150c64948259a2a140c67946b180ea0f4400386b1004232f410c9221244e496c1f387031921194600386130c2a2a4400386130c2a2a2432889f70c22183c2d183d506c2480c0038703244216a4546802123ee4a52328c0070c2618544fb8a8907d2209430986150202488400383eb0e060f44546821b1956084432883b1189632ec0d489e8955b08546794aa38a0232ea548c10119612a36003807100d201d46678c69243632da544c101196d28e690a865a940f47dc65b49f7800e184c30a88fb820232ca412c0070c2618540808cb48e0705248fb8cb88ca300ec1b080210c1e18441a4806109f619c42cf87870b524aba1a4c021007619446a44007a3ea001a073ccf71a86184c2ed86110a2a34e42818bda800f039c03a806900e6347c69e92e3058a039c00386130c2a00ac412421786222962073c0e7069247ec10b92dd1ac9039e1a480e707a234b21a4d1f506910e5e51c8a068693085c47d803700420d2407392212512018433987890d5a1a4c1cb8d3d042e001c01b82c501ea000c04681c103aa321c00c8cea872f184430a81d11a1d0d260738d1f042f0e5c10b42fb858a09a44fb4217a3ea0d2410b8d392442039c30b82fb0b7e085c00386130c2a356c68585b3058a2a321a4c0e7042e346a17dc21701ce183c30a82fb0616346c1a4827b035634aa1a4c0e71a36065467c42fb842e039c00386130c1e18549108d2d07d62f9217cc7710ea1085e8fa82170c26183c17c8a8924424a8400380e70c2e16fc17d821706c200dc01086130c22018433886730f0e1e2438787010692350c68385b30e060fcc94f8d3a86932a2491092a1006e008403086730f121ab4349800701ce185c2df82fb042e2a4416283489523184c3078d150b662fa431984c91a212a2607382171a590be62648bde842f039c00386130c2e1844910821723ea16fc17d82f902822f7c6a18d0707ce16cc69d854317c10be600380e72442085c8fa86170b7e0bec9508361006e008403086710ce619d43c387890ef61c3c34986ad0dee0be41a482c51a8619e62d983f68693001c01b86130c2a03d454680030446070217dc6130c1e184430a92711a462a2c548857d15190be630b85bf0c26183c3088d071a0a34542d98be917c218cc2c28d111a920f9c6864217842e183c30a83eb05f22f7c95d922c85f3183c30a830705f1085e07380070c26176c30b861105f616fc28a82170282050c6a183490b6633d469092310a060f9c5ed8543247d0d26309860f0c222fa45f0858517b9085e8fa80e705f6085c1a481bb006e008403085db0a2a185c2df80070cf22a240ca8cff19ee340c1f382c5155a49245514a898bb61454309861519ea49c46918503151119e60738007175e065467b86791a052ebe68c86791a45085e8fa82168693039c308861503a24b9217dc60f0c2a0fac17d830717bd0bee30a860f060e184430a82fb03a20d2217dc3e906c2039c01b80210c1e184494282fb00c10d2697280e781ce0e5c6a9839707a20f84309860f09923592073c0e7069223ee0a092d686930d240738d528cf3184c3078615058a18cc5484349a3ea039c910803700420d2433c92a100c234f467180370042488407383490cf24a8403080070c26183c30a88fb058a2a443198d6a8cf3008430786110b4e343c27d8d3d258635a41088367246d0d260739221006e00841a48bb52542018433987890e02039c5da9221000e00dc5d7867907ce4b643818d5c976b0fac6b2434981ce4884003834891f719dc3b4873b000e4aa496543498c26183c30a8d3d18c2343a073c34901ce23ec0a092cd191d23ee8fa80e711f62ed49018d54976b00dc01088fb2506018433887870e1e322c5da8d389917039c6ac48fb81ce488401b802111f6))) (q (q (ReplayFast.packedGroup 6 0x183c308800307d6169c27d9221244e184c0a080eb1a1a35745038d4f1ac2084401383d506be018433a877b0dee48bc1a740eb8282183c308800307d6169c27d9221244e03ac04291b281eb0f6c94040eb800e309c3288c3b186a310410883d3004e0c841af9236800748849138bdf000634ec69f84791a7e0f740038c2f244234f447d8d39037e009c19080610ce61e243808393075e004469b4003a442000c68682c5000e30dc30a800d001648f462388b280072f7c0399221244e174c309861501d602140e08227048a08ac11881d30b5203d430581c3000601e46608cd1198e0b1423c8a8f056629620e1c6130c2a333c6b28d0f1a6211e4162830f14b1000e03086750ef61bdc33987890d5a1a4c33887870e1e174c3058615000633446888d6d1aaa34cc162928f06be0c3c53285270699000e23c80031a161a9468940f5810a08c42d4822b03a6488412281c117be071403086710ce61e1c3c4870f0d261ab40e18d651a1e11e4001c2c5243a000c07a41c397be488418c8d111ada3554162921d06be070c00183f3071a03d218ccbdf244211e41cb827f254e197c162858a848b08446888479037d089e1ed92a2838b0714667806b001631a20e2c07900de494a0e0c615004e342c16287ae82bf002c10140eb800e309c16280ea80e7057c0398ca9195a001c60f800f0316329a0afc07302be33dc68c8007185e003c0c58cdc830349646648d191a7e11e4309831915dd057e00381c502be1c0c61b415f806e05040398181038a185c2df815f0382193c11383f5000e30ec2d9876b000e30ec30c860f0c2e185460d83cb076229cc1798b84844f091411341c180e606040e286770c2e16fc0af83f50f15057e9268141006e348c6818d6b004a0f4c03d80610ce61e24356815f000e0914621415f800e310c01b8d1524ea057c0e081d7001631c2113c0070c2218546128025044e074c0e7478b800e184430a8c2718760b142a19262848b184430a82448ed701fc0ac470381060562327c0070c2218546148245801e002c4d181ce838b01cc0c081c52442347466683111ac6183c30b86110c2a34341628a6114ce15f42df8a62838b48840398181249a050401b85db0c2e19dc2df92330a2a1c0c162876b048a19cc3c486ad038a057c32741c58c2a07142a18cd30622485c53147039a2a330468783110b66489236fc0070c2218546218c271842150c16292e08cef34149488d22830318449598073249a050401b8007030230dc67d8d0d004a057c162800b1a1a347463281d700da070435687890ce601846ae83d51a9d0c4e68682c51a3a3334188861514b50bee33b8060842f186c30c86170c2a08040988217058a0bec189847919a24a2c63643138c26185452c89390622075c62742fb8c2618546618c591a42041c23c88b0842f184c6828c5719823444083831108f22302107c0070c2618546138c29184246941628216830301cc0c08313041d09161e9924e841f002c30d86190c26185c30a820107960914162820f05f6347c6b281d708f224e2107c61b0c2e0804309861518b231b423c820f12710bee3098615076224dc53781d708f23482122c61b0c2e08043098d0518ae3444687847907622554107c00f18a506060038c27058a184c3078c7501d7001c3098615234a2a12039c615243e01ca073d241008901ce2ed86110c2a06040399299028234ec67b8d071a86150c28a8d3901ce140c0758aa080e7083c65880730e05083e0398bde830309141079299000e176c30886150a2a06046178a8b1a75060610785db0a2a091494c85df03020a3c30a82c505f633ec64d8d63249209a44fd42fb848a083c94c85df03020a3c17d46b1913a0bd445642fb858a0bec2ed85150c2218543588d030a862932358c6110c2a09a464c8ca113d21b7a327d2911a050bee2ed85150c2218544fe89fb0a86340c64f8d5a848b083c2ef8181051e341c6798c9304d234542ed860f1a161454412862f1491083e2ef8181051e083c6588ca9191a09a430785dd00e632cc2268cb9086e18c451a420f8302083c2ef828f244e184c2ee92330f1601cc1e8844d048a0bec69d8cf71a7234fc64b8d3d064210dc23c8a2d02fe0d445d6864f0b2a46ac47d42fb8bba01cc2268615058a0e5c64e82fb19f6353c6af8269086e27d217dc6190c2e184430a8c9d08f233fc13489fd071a27c400583ca848b177c14780070c2618546128c1d185e469417d420f8bbe0a3c6838d0d19e6324c1348c930c2617740398d0b089a344421b84791459060612281812532083c3588a89810a0192107c181048a083c1fa86b0841f09140c0820f1a76358c162862f24f5083e0c085db244e09143588515041e184430a8a89151733dc69c8d430a06150c0738aa101d248f44894a89a4660f4430986110c2a0b143b58a891516150c669807900c219cc3c48693254a03c23b5c76b1aa52a26162923325220f446818cd302be01e403086730f121a4c35681c5071a47fc076808d248a47f2358c0070bb6184430a8c25185e30dc62182c50a86145436f8c348303216410786b1196e328c03c81810f151ac63c58245041e0fac0c088fb140e1ac466880791769281e6ae8079199923ee69e807919911ac623c86130c1e18546304651800e308403c8c3a848b09140038c2707eb48f48d8424587ea) (ReplayFast.packedGroup 6 0x17342724c1f8e361d1427285cb081d307620183f4983705bc1314c13866e2fa6200842897cb17845f0c4f317bf00742784bdd8802109a5dac23d04c12ebe32586b2975b0cf42164b85a3ca497a57bc1c705b92ab626d8348954712841cf84949543128c548c0f7092d2a362e987109517028c1fa4a878806125253ec2e30c5129ce052826294df026c0884a678d36078a34bc6d10d2d29360e3855a9473136c2794a2d838e0b5a503c237059527f601d803913e3134c2a549e987fa12024aac4a109350be617c850685ff0b1417f49398cce1bd249bc02300d6238403088fb8d021992470c10b008122d626e834891630d6c1a688af947200ba44ecea5076a40fa25ec4bd080a1252412c48f01f51ebe21f84948f1b01bc1da80448e8f16943a385a28f171e2c1eb83e122cd1e2e8bf83d522d11e2626f85e68f0f18942dd4781894e18a23bdc039042248423bcc2e904b91dde36d87758e5e11ea3b9c59709f11dbe11e825c8edb0f5c356476986da0ed4017924b00851d8e2b384f48ebb167427c475b89b613c23acc5630b1e0fb23aac46508021b3a3a9c31d06951d3e2c880648e9315b4314474187d61d023a3c4dd0a211d0631a85a48e7f08dc163473d876a010a39dc4a5084d1ca677d85011e0d1c862f486288e2f1ab4957470b8d461742384c4a50c511c062b086be83ff0c741a641fb83fe18940fd46ff8c6a0c220fcc6570ba107de0fc81f68287050c35646f78d961afa073c03501cd1bce01c921c8de301d491d46ed87ae0fda33ec08d0cf91ba601a926080c304e403046e782724a72370c3d525711b7e1bb91ba805f008401740ed806e03b2022c035008903be01b80ee869b009c1a64041806a01021cac03b07290d2e013834a86a3009c1a8434f804e0d3a078c03701e102d601180b48167008c059439380760e4a021c0350085011e01a8046873300ec1cc40f3806e03ca0afc5e902bd1b6e3c087728d931e043a946bb8f021ca235bc7810e8d1abe3bd87588cff1dec33f46ad8f0e4a32004c78700111aae3c386fe8d4b1ba437346a38dd21b6a34ec6e90d911a6e37486ba8d271ba435546918dd21a72347c6e90d1d19de3a087208ceb1d0438546738e821a6a338c76d0ec5197e3b687548ca31db4384464f8eda1d222b0c78d0ac1192e3c6875c8c7b1e343a7463b8dc21cfa31cc6e10e2d18de37086f08c331cf43ad460b8ed21cea304c7690d45174e3c486ec8ba31de42e845ad8eee17422c5c7750ba115863b785d08013192c00441c3826e070a2afc4a723cd1576307863889e717ac27942618bde0982131c5ef04c5156e308855a8ab3183c31e42d98c2a0b6227cc60f0c6d13de307863a884f17b421344978c26125a27ac6110abd126630984988937184c24d44958c261252278c5eb09e112be2f584f8893b17ac27a442d8bd613da215c5ed085910a62f68428884b17b421243f58bda10aa1f6c6110ab90e5e3088560869318442ac425f8bde097a132c5ef04c909762f7825c85bf185416f42db8c2a0b6a16bc61505ad0c66309849c862717bc8dc430d800e30d2122c0071859089e0038c2e842f001c62041f783ee18a2107c0db02a1070e01b808d020a03b20e0c6c503031db435b412d8ac6170a095c12d0c4e04aa0afc4690c1103d625884af15ee0bfa075c66500e71e1c3484061811603040594003a3ee000c0308007183e003c656926b194d01860018cb524424a64659832107b632c46558211000e307c9138cb719760d7c03081c119450186013860f0c2204ec03c80610ce219d43c3877b0e1e1bdc1f6834c800701cc00180eb1a32001c61792211a0e34ec30d86190c2e003c66e81fd001a002c91e801103aa320462e80f51a6d03ae00381c1185d01ce00183f502be0b1407580732442001c30986151852070c1078a59061a0604616420f800e49648d241c3800e30a461b8617188616fc3c54181800e30d430986150bba060c13f9259183a469461e844d14f9057e0759221000e309c6868d050c36186430b800f03fa0034005923d002231ec62b8c531a1203d61e6810907662212075c0032442186c30b80eb01ea0604007815f23ad06060038c372522310a07ad221000e309c0058003000e4884613800f010e186c30b818081d7000c00380eb038230da075c00301d603d40e0c00b010e488430d8617001e0606101822a81eb0b1407a8007186a06041908007186a30ec620835f004e0b1410880872442489c2e986130bb6183c30b86110c2a08ac43e81d3184613cc0ae921d0d5e1dec37b834d09f6169c1f591a50a3a2a1a0c0c0071876021c30c86130c2e185460d83cb076229bc8d991a481d7488400386190c2e309c687800d001e002c91e91f9002231ec66b83cb18ae34241d881091a26138c4704003a442000c0758d3b1a0e06046a185431a8634642ed86170c2216f46a0850d1a7216b460941bf97ae190c57740eb80064884189800301d648840df81c3058a07020e2c0630991070e30b85bf0c1e341468a8cc11a1e0c442d9862f1639070630c86130c2e184430a800d001648f40088c47079a22c445a838d115d06fe00180eb244234b41f5800b042d03ae91080071852083c92c86de800701cc91580030c1e18441f585a30b4e16a427d80eb1a760d2469e88fb1a723504013832106be0d3495a86f281d7)) (q (ReplayFast.packedGroup 6 0x2ebc4fe47bd8ade15d43e347a78f7a1e9c2b4857524e61f123dec039006a05ac0f186b30c9627f432487bc8f4f1e842b387a724e727f426987610d6e32f2938c241051132ce04c8cb2997b05a465e47bd8f7a159c3db45b78b6e0ee2935c465084949a617082d6993b147464e52658e8a1a9a931c2d905be0b8c0e5526184ee061a92dc5e30a21496626d856509e509ce139855aa4a708fc17082d8a49f0fac31a84c8a49b101425f8444a49712fc61e4e8f86563182558ce8f15623f8229bc52d0a4214dc60551bf86c2474a5a8cb4b16a215ec5ab4b4b8afe15f45a54fdd9fba46fa594c08504611b7e7ee8e470dbe392246bc9ad1652026c46b52498a7614e45a4452b8a2e14b42958b4e8a3f2d2428f8b44a48f100c24b449389260402922c36b09c60cba91fc4f9060d48f61f38491099148ee115856f046148de56b8453160148ce22a845b172d48c62548134a45f12941fa522d87fa103a915c4770989489e2c68512a44b124407d521f86b6458290ec4070bcd3a3e08581051d1d486e2f2828e828f051c21b80b4a3a7474c1b6837322e1485e25083caa423042c0358042a41f129c5ee520389e248062f083f4a3ff129420083f49b9b37346e883551b9d46961af91a4a3a7474c8aa51fd8ad6346a8c8c1bd232147ee17280faa3f31c8c34e824ea37317942264fdd9fba46e289ec361227947de1bb9130a3eb05ac12791e799ba13b28f0c59923b9361e71f83b31b0d474e1bc915aa37740f41b090409fbb0d841b38fdc9c6f38dc8ab837322e946e68dc837706f245d28dcd16d06f645c28d2c3591c5d467e26c84f2a2ff17842244f239e4638026b8c5ef1ae13f761b291829d471b041274e89894a2f726ddcdbb1fba04247514dbb82160414744405b8aea016c1e74d8d86420e4a6bbc16924b935d66ba8d8f1ae6041c6c64d759aea35dc0848dba9aeb042c0828d74a2cf15b42b183a4a16b00b429483471c7540fe36182469df70b9477d464d8ad613c2057c4d109c902b605780ad0c993f661b0835f1c953c562b986289e23026420a48b1863a22c2709c701048d36b60c5818f1c2530966128c429b1703246c540d3818236b2065c0cb01b2031c0668f148197034c79b80cb1e21034e06180d31f213f1e6da80c11b3d3c9620f86289e47062c70a49ed85d627b277dc4a301ee04ba754c6c104913a7e06380cd1e313a361b990509cf3164c2894ddb832e376a73ac2e10c5135c6174919e9adf37140cb8dc69adb06740d790189ad7079c1154d69894618a26b2c09924be1b1c33b8cb29ac73d8c6ca819d1ea13586651925e9abf06540c790749abb15cc2574d5b89b214426acc66106c200ba6aac2411aa70b8c16c4d4f894604d26a6d025032a407a2cdc59b09ba14326a4c6350b4d351624781009a870b948cf44bd89420e6c25e4d419a7e179a372c4110e3a1b9269fc3e90aa20e9269ec6710a8934ee33887309a73192c35f4d3781760a3a474c6450c8e2bfa42acd3710aa1fbc04c88e890ab025404d88549a6f20344498097137d34ce11d80e923a534c6395810e9a5b164c27c4d2b8802179a692c329082a1c7c391864f0d3a13ac2e6824a9a470ca4690c4d309c932a62e385c91951347e202844c9a3b0e7c1e64d1b89b213c2610c6c30d6e30841244d198afa30b62698c2d0a89345626987430c961512689c57b09aa1512688c2eb0aea016c1004d0f9be63436862835b218d342e151817f21a1342626984e7184b30943a64d078ae605bc1014d058b2616ea681c0971965340617791dc99ff11a48d74cfd99fa39e41d78e7499fb0ec41d98fc699f70c843264cf9865616b62d68cf78cee103a67ac56b0c5133ce25483ca99d73cdc79181071cb1325e64b86c699cf17b43144ce389ce337632786c499af08d404a824899a708d41244cd19e62041c7294ccf9bde06a485a4ccd83b2075476d4cc98d824972663ceb503ae41da661c1671983134c273430b8616000a65ec52f09cd32ee26981bd0a8d32e61c6847a996f119c8ea4cb58bfe4782659c3fb08aa1042658cf331b1e06747a14cad89a606f41c6854a99531044653c24919471a743914ca18ce21b5a64fc64f09c932760b38c429917101425f8318990f321c6454c9b8766104a643cc871e72042474f4c998da61b32645cc8b1fb1325e33b84109927101424d4c9184921bdc1374c8f821604147464c8d8b1e16fa645cf2502163a12643c105020e396a558c1091d510e661ed832106a22ac41cc415b804a056c0044c8180760f743564c7b835e31a48684c7185a603e2636c1e7039131a66348e1503324302634c1ad032606ac7004c658a6214ac5a6451f8a3e149428c8b469833319460c86410c862c6a60ccc190c922c7a632c6450c7e191c58e4a91880a2a42630c4d309d531761d883af1cb9316638e8760915f22bc1a54273872e159c1d1426b84d6172413944798762010a09fc361069d03b623c8392811f04fc04780ec98af014c1004c5387c613f41a64c4f847a0ba412f4c4b85a60c0a623c2b7235d27b6254805b026927864f085390a5e278a4f0c9ed0a662782621c4d109cd18f631e8742988313449234c3d880a125a61dc331085530de15b828a8d9f100c3674c3588061092617c5630c5130b62728c298d6e1d82613c56b0b85309634e82469847127c20184269843) (q (ReplayFast.packedGroup 6 0x315c1718c2109124a546958e050f9e4a46484864311851f3e1c581bb20de27c43b0871d0d86026c8ea868d089e1f3a8f2c24123c9308694c8c212522315c1c581bb0c5a4a04947929b120e026c94e8bf91486135411a8293252e152a94ecb11142613542a587610d860a54669529b8c8e2bec4618a0909aa026c6668d390a9530860dd80e718ae0e2c3168d2d251e308494cc9e117fd30869408c212532026c48352999602290c5f88235052627c494bcd3904913086323928115f2230c5048afb159627c4195809b053214646108760a52b170c0f384f31a7e16ea948c4d902e213ca6a0c1691885122630a85e909ee1c8427c82d109123502947c30109ed344e19591c286ff0dfc008838698af128c07b8d1281cf039c17185bb07d24b1462b80648e571cac4f44a7d8c2a29f2946c60f0bcd47160a788668db312c423d4549894a0cfc54540e781ce15240e891c509520bac30a86290bd218b2165c6d9059515262a481d0a50b2e543228b968a9315248e287da8a9315248e287d4a5074a0c324864718054a0e580864515fd15260dd9283250a34ac2a4862d8c5a4a2e32392898c7e2c0a316cb010c86301a2a4c2e30c2a0e2c39083bd0c5a15243218bd712120ff404d91d5089e104438f867113e2152c83784cf09e1152657183fb1606230c577854901363f7620887f9889e4752316c0a902ae3f7422784690c5a190c3fc8b43121221c40a78f3b250f3cf41aa8f3e8c5b2c0c57787dd07fa10442a4c71f0e3219c48ec85490c5a11ea942c77307554a0e8e28e04a503276c93ec647133d49ee1608cd8a4eb0c042ac52738cee1d2a91fd23f0ab149a669d8480a4c7178422252298efe1b0438d82490b9e104262ccc590821488615391f9082147962f486150bcd476e361824e8afb15f42c28b4c8ff3026c04c87f8a38b4ab427c4fdda35e112c22285e501f6354c13e83089edb134c7b68d228dbf3f7436f51a587fa27a48ed840ea347026c04c87e48e571cac5374f6987d216fa073cf6901cd43e654c870515293da67b481d0a0df2be43218bf29ff3190c4ee4a07940e479492e4f6d9852152a7b4c4a101ee468c24b4d198c862e62073c0e71a3207423eacf690c921f527b4cb030c822bfa702c9dd0c86267a6b6ca5b1abf192454c4d59865247126a6c99f16a719244ec4b4b96962d4a695d26715f9347657e864917f934662508d13892e175c3098a7c9a170a4c6694ccd8532334a663c171085932ae199838299133d947b686331ed131fe0b48f4e98f71b6c3b040e781ce074263cca9d18cb190c52d4aad972e191c56b4a919682191c55e49e18c8e2bf23edcb990c862b5a3eacc050c862bfa073c4a10c260b8c16986290bd213dc3ea85eb0baa17a416982e30fb612841cd838b075a074c1e7832300ca006c00e8335040a08a42d189e1152248a407347dd8132026c3f640e78bd617542f4850f01ce026c47f8909120a1f7468c40e7988a31e401280e695232ffc533c64517f927864e989d713ba27644f08d189473026c20a91df021927f68fc84148fbb1e6c295891881cf32246428c7f18f20f5c0378149042a039a3edc39b00a601923eacb970c7e2e623e9c5eb0c511f3e20882910b9e09223e4c02918f51dee0a0877a8f8f01d46ac47c5810600ca3e0cd6d1a991ef66668cc68f67149c685420f80e2083a17fc21105fd1ec62f192628f5706646af47a986ce46923d3c4a11a391e862f68d2a8f371464632473d80de1cf23b4c56d0b851d9603787688de7084437946ed80f21bb233ec0cd0cf907de25181f68773127c1dc405b8952016a382c51718851b5e2518a908ceb15ac51c4061804601822dbc069008916c601b8039244232aa157c23f24d107be2b28aac83c7154c0e541e183c21eac2a082ae83c307843ea87a703c600d401c87ab03c216dc2b581750e0a3aba0f1c7ab03c2078c3ea82af03de00d401c856b0f461f143e741f781ee12620f7c7a10c46187430b803b006a00e42b9856f03ee07bc3ed906f13fa1d9433a83bb09c643e20f1c7ab03c21e6c3d083ad03c6018c1d241e38f420eb43118037007216dc00b805d0f620ea40e587a50b621ea43d981e3046e1b5c16547a58c4a188c07b84970bca46f22d8c7a10ad616c43e7832b0f911c160b481650f4916c601b803b006a00e41dd8ff90e0a1c3407b86d10d3616c43dbc0370072281a3d8c013183a0ea23cdc1e10b6e1f542b5879b0f4e05d401d8039006a3b5483790f9001606a470247a783c216dc0e5479b8f561e841d686b587ce0e920f1c035007206040b281e28b6f15bc3ea41e18f56078415745b1806a00e43d8879b0b5f05ac0f142af8f42188c01d803500721f4c2b485650f461f3c0b581e30d6a1acc35c86c323b219d41dd8323064e0cac3e485b1084a0fd42d780910fae1e54157824e8b6300dc01d83f9080612043e643b981ee491a0f0c03b007207842a48d130a9615e43e884cf0a1907863d081e107721d8435b87cf09a632f22d7c7cf0f820cac23587c8877315cc3d141e1807600d401c83b90a921d9c3b2869b0cea16dc0f043b9806a00e41dc85b103c10ee601d80350d7219d42d783b88f431e842b585710f8e19243db47a18f9e00d401c87a70f7a1e842b685670fba1ea43e2c9fd02d6299c3b347a18f7a00d401c87c70f42158c0b587c503c6) (ReplayFast.packedGroup 6 0x4a5c63047cf8f9e1d2a3d2c2cd0f4a190c2b789468f4b0b342b7897a8913072c3d242cf8ada15bc1d2806304561702166c615255e128416784f90af2220c44982cd0bd63084314888b17264a3c696838b112e22fc56d8ab715aa13542fe8488917f34b4947889717220e2c26a85450ec21b0c964816125d1225e1c58a271442285c26a85fb09130d1c2a287610d92225a166d2af09420b3c449888309f215e4244838b059a2b6456e88bf12850b3695782cf1126220c9478d2d09120b344b08b9d174228a40b592c9114f1b143278c9c859b128427c8579251e34b430a838b114e13dc39082cd092e0fe4463823511ea22fc5cd84d5119123d64ae895f09a623262fe92ee918f0e2c49788bf1449229e1c588a7117e191c5cf48bf89a605ac2a28c2925ad229e32389629127220c16792af094213e42bc928f1a5a122430a838b123a270c4e0898d09aa17f42a287610d6e1b2444989bf0bd6308431489a7111626e4452c347112f14a428248939a5a32744e04883859e4abc25092a7251e34b41cd8615110617ac610862911162294449889711ea232448988a70bfe08d414984f725d20bbc0b092c90d7e1b2c0bf826c912f18542f5862911164a3c04d890b112e283c5618ae713222c5a44bc09b0c8e292c5aa8bc91a1611441fd8c96912734b444b89af139a279c1a384f725d20b3400c80650b8602049668892914b128430a85eb0c52222c27c8579254e4a3c696838b114a23dc48688bf118e248c44f490d8c2a17ac314888b09f215e49478d2d0136242c486894d15822b94588899188a20fec64b8ccc929b08d404d84d50bfa15143b086c30db633341fd8aea921b284c5068a0509aa0fec2298c5891ef128430a85eb0c52222c27c8579254e4a3c696838b121a23dc27b91d5059a113c24b83f90bc213c4191840f1146240494f8718922b135469e48f78c8e245445488f7124713542fe823507f64bba486c4a1251e34b41c589911217026c30a85eb0c5213dc34691d5059a0a4422784970bc213cc2788161064627f2452c4a10c2a17ac3148d2d09f215e41c5928109ee4754166844f092e0fe42f084f10646103c38f86710a8a13544ea48939b7614a47c0488ba4960b3427b4883a55e128416792a7251e34b424489231106225c445890d1192244c453816b09a24b24362864f030213ac19192dc9107128427c8579254e4a3c1c58893114a134c2a287610d861adc485888302d64b5a485c94d1111229627c8579254e4a3c69686151216229446284d50bfa08d4323854512221d8427b872125861b6a4a6c16b2592228a449cd2d0716224c44092eb1129248e16792af251e34b4244838b1246026c4ef8bed1fba25345868a0f02d613442fe8235049a1b1435f864f0ac2310c1fd851b0a322b9c561815f162d3f7604d928f0942185494c84f70e420b3424b83f9147e342c36386771fb94a962fe82350e02342a4efc09b094213e42bc928f1a5a18544ef84f70e420b3424b83f9254a4bb45828a0b09aa17f411a92ef98f61512952c09b251e4a94976c4d30a8a1d8438e8fdca54b026c6968a3b1a161b14338854509aa2faa62ccc590a894a7e26a929d846a34f62fe856093bf026c69689df1a7a134c2a287610d864a7c4a792a5142534f65858b051416135469e8ccc93bf34b44c8c6472539248e9478d2d25da279c4c8892313be05d40c481670a3a05fc83252ed9a5a13e42bc838b1242274c4ea92eb89a615143b086b7193920161528804a5d30d0425742cf859e1f6a973c235048d476e66e824e859f4abc24482cf25220b9425080f7092e30f62f291c0984312849714a398bc64702167c615255e128461092e30bd60e2c702862d1a5618a404d8a3925ce4a1c2028c3d0d1a0b3c14885e709b22bec1a092a9095e1d840b091daa5cf28e45815287a5ca18b251cc62d1c0a026c081864316864b9461e91d501ca113c054815710e2053c9438a38a5cb11bc8ea52e386660f3c0058caa98434abc2508c21254e4a42970c64312114b763b483cf043600f40f252db94864b1c4bc52a78c2a0b9407b92a6a5af134c6308323079e16ec2e1803d0af2086c2a28baf03c9308669584891c0a41bc04d838b25ae251c0b5862d25b6134c61052dba576093a96cd27309cd4b5e1c5864312f605ac26982a7049e308661086c4a5a7329c65952d18e461a3c07152cf83b227c2965c14f10154b2611a8293048d4b1e11a829302d6091a961c3f925851a46195803f0d2134f669e86c4984319c461052c3859a125a95ec67125794a7e696929ea57b15e42a252bb85221a3295cc085045530866108544a56b08d414c8246a55f1224386c48b07491a4604d83bb0e0e1c3438e8691082629bc1fc80e5092d4aae1f485ba8917018c24552a989aa16142a252a7892e175e2eb8628a54b05ac11a824c8def0fe4208448b84563da2244c2e30c2a039c24486f70e42122c16d91bd04820c2462bc77307491bde556929918ae0e2c31684f7251e0bbc94086f72547241c950c64711851bde696809b253e4a745098b11046a17f40bf829504da1bdc669529d81362fe452184d505264a74669529f8136191c5048afb199a135494ec6c50ce24a6e2a2857909f14a5e3a5874d0d3a19dc94ac24d0b9e104a610c5790b751f3e33b84148913039c17187cf155a12243ed47cf81ce))))) (q (q (q (ReplayFast.packedGroup 6 0x33fa991d1d90e854c660078382a5a7476432592d2a5f30cac916927309d9315e195898c85330b9462b92f905314bee048844f0821315e62b92faa5372b2c3218b7898af4c643ea929b18ad4c661729319053208fc30a928319ea470408f93219a7a0afc12f531f96ee4c763238acaa6372b8c3248bbca63334f497dc68d25f60ae298bc837262b1924436531396ea1924565531195de19245e94b3f957a192459f530f847e4702986c2b90d194c2e04c88bea6130fec2d653078d1a34f415c4d438c2a350a228c451165e1154423530585ca08fc07b91c0a607018c265530188be26aa97fc579095a13e297ec3e7074d1146228845f10bd4bee17292f9847e4aa297bc309055d4aa605092a8a5eb436c0088e00921708d40b2890a987b03dc1728c3ca5df12b417784f6a5db005c09952d3871a466423f85cb0c094a6e26c824105ca1a34288903f839609ec16b4c578ad626e42d380630456170a610c30905b1245604c92d285330a6448a928294730c248e7491589460b9430a8cf485330a649404605895a4a6a14cc29909132f541dcc64715dd0a666108299091218b469e8a43046a25e41dc82e52506384c30280e5122a4bba302c56b0676315a244ca390c0a180c31692991a7a30843239283159612241c682bb227528e631692991a7a308497683fd0c8e0b949418a09055a2b2c2b582350bea0e3481f832314714bc62cb85baa5db191c1dc8ad6a07f315c27880e5099e47448cc4c7b89b212724f8c56b233d19462b584ae85334a049788c2125da0ee414c8a4316ee2d049678bd517fe08d419289f10ca2262491649158e5e059481f465196ee0e3438f87190ca247641db847b231212b46018d2d122a2fe24f8cb77071a301c2fc8641180615ac4f891fd003a467a4f8cbf918f627c214cc64715de191c5658a09046a0a6422e864725320e3451c92f3864a2af251cc2e5245a469438f872301ca194434e8a3907760924123803d01220584099862309e54bc61dc8aaca5df2ddc9678bd523322ffa976c2e525d72b9c31652dd8886179a96dc5eb09b2179a96bcb79064a2d0a36bc4bf0dad262696b886e88bb1174402c461108d0a7e4c4829f100926261598988a5af117c5a052cf97aa0ff45cb47b38f662bea955c3e70995115e22b92cf2555115e5c38b9708ae2c9a967c45308ba2cba961c2ad1c254aae5a08451177d0ee617292ab094e18541728cf507723532957c3a711270f9c44952ab847e0294954c17304c54a9e405845b13914a7e172812ea52b020411743b986860ee27eecfdd08b6118c5974fdd908e115c42f4d3d85ca2b9a4afc06309891dae17291ce825f04bc3b581328773129c69e895f08060ee407b84c1093630841d24e1394860a4c580495f8c2a0b942538d3d19ea2b9c4af829524e9257e4af84a71c2610941fa809105ca34f493b8ae71842185467a8d1d250649d423391f3046a092435f86cb23360bbc95484c507ce4a7a709c61505ca129c69e8cf5048610047ee929492bf185417284a71a7a33d42f592a7084a0fd47098091184249d414a8d1d250649d427b84f908ce47cc11a82ef017a092435f86cb2552257c94f52a9977a32d443652a78c2a0b942538d3d19ea090c200928f252b34749418c2123e60ea405e9275253e2bfc1499294a53f192441b8aef15962af4571838d07de02c47e55295880202f45ba8bd3177a21b41c680b105723eea93aca410c9228228f8c2b9235d31ee26a8c7aa3b717cc2fa8a2e95cf0904573519b898a0fac8ee4fdd8bca0b94573c30115cd384e30a824124ea0c046a1c2d703c6179a67ac5eb19e934f625382e50bd61854314856b0fa933de2b58720999b10648ea4ca782ca091a62cc0e52331315e51c84f0985310042338424984317ac2b888f68db30ffc36c4c1f84820c0416c4bc983762ece120830105ad2e8600583828e4f1b043934b9b8d761cba53ec56f14f9122e66e8c4286eb18541ba42cf8c4616ea073c2cf01ce0ea42f6856d094a122c1d542cf81ce127c2f68b9b074a0fa4167848a973b02c4736448b94fa122a5cdc0e70806127c19f856d07ea004c1e74b55a5b62c02573c1cb05ad2b7619f83ce86eb09043d0436f86ea0dbc1b1915495b7178c16b4a29a336181a513c16512f5289659d8d2d168528868ed8c60942f338c12749f1980e4aa45fc49e78122308a4efc49f0806273600e801907e9270e93281b2937f2e3c64e895a937315ac2dd49af8af2086c2df49a7846a384a4c6c98d1a4126461948d23131b33dc3a5498587f62eca4b0c56f0b7512262b5848892bf0fa41d3495da576091a4a6c4a923e1250e3b992c4925f191c2298ae292472fc4489c64715f10b3632886711d1e4b3c1dd40e7859a039c2b683a8921b0264208490b852a091a47bc6151a8523d607281bb237923261958c1e81cf039c166848989160eaa073c2cd01ce4aac1d342cd859a15b462b84890fb5231e04a885291270fa427c488b8c8e251a244c489059a15b462b47a581721132348c1bb13e11226166856f071612243d289030ada188c4eb888b11261a445b948938ad62fb2445c56f13091e96166856f091238143d2888b112605ac1958e8f0e961d3433b869d0fba4a5245fcca70829224e166856b20dd222e16688931115225e1fd85609127190c2b68aca911715b45bc48838136) (ReplayFast.packedGroup 6 0x134c70281bf0abe190c5718a0909621dd22afc70116050e460bc930682f70cac4ae417980560b9411f817b0c8605e451c855f0722300443887db2712057c22f8b42872305e42af8a3902f600ac14c82e51a7a0e444ba8b9316e621ac5e8815f02ce2cf422f853525f10e4611f815f068a0e444b5895712b61ffc512895287234abc1c886b3146d0e461c888531096211c1c685351a463db447a874287231aec1c84a2588be1a4235dc38d02ce1aec5938e8f0e86470407292d28d770c9c016909d001e38b21c8cb5f16420ff41c846b390ca4dfc598829d02ce08846308535005a49920bcc23f05ca05e40528aa1017a098c35d8bbb10d628fc05891f3167a14d435946bb85ca08fc0bc80a504c6058401582990c2a17a425386290aee4dbc07b80e502f6190c35d8b7917822f5c4bd84c7071a0ffc240872f0d6e318464e832723e6289235dc2e5047e05e4052802b053218542f484a70c5215dc1318aa126de02f407b80e502f6190c9bb91f303064cac2278b9b1f421aec5b28b2f16d22eaa7d0c2e5047e2a840c191f326de03dc51b8a1d249e4cb25cdd36f01ee212c423886516d314d499646bb8bfe134c05886bb07fe2da45cd84ad23320e3427c92bd0e611aee598924f0d6700b40078db882f305ec015817924ce25d45c98b73177621ac69e87f906560fec51f840f053a17fc05881670e3e1c64982864f0d964ddc27582ef0b9a09ba0bcc17b0c8608fc01582e5260a05e44388bc10fb611549c4417985ca08fc0159305270a1aec0bd8d3d255e4ddc8e080bd05de039435987f902f20ff4348884b16ca28745cdc5ff01622da42568d2d03122dc428e817f1f612da65cd847c82f32eac5b483fb065605e2359cb5f10a62e2c5c38a23071a4b4c0b3829b044202c43a186b30dc63eec0f2831b1f4231841da8259001e3a7c6da495d86522c8235dc17b0c9208fc01582e51a3a4c4c982886d26362e549c1931082f708fc01582e515fa2b2c0bd8a390abe2bbc56b85498ff21a420bdc83700562b2c57e823f05ca2b8c0bd936f1542039407b8a0915de17fc05883ff23324cbc3978b030d7612c43fc843a82f700ac57e823f05ca4c149c0402b85ca1854254935b0faa347469e9275005635344ae864912ee05ac96491d50d8a193c630817b196e11a45ca8329167d05ee30a82e509524d6c0158d4d12ba19244bb816b0faa34f493a8d1d09a64c6c9be817b0a922e524aec61505ca12a49ad87d51a7a00ac68e894715fe4c9436b8cb7271a4c441fe895ca64b185417284a926b600ac6a6894702d61f5469e92751a3a2b8c0bd8ad70a924de49bd495d906e4c949c58abc82f708d426983fb0bfe174434e895c8057185417284a926b61f5469e9275005619244bb886d02f6157c9a3931b017a2cfc058822d044214d47db417b8c2a0b94254935b00564c14988864910da34745ca83fd02f6057c59f83918652117c9a6438f8e9a1a4c8c5417b8056192430a82e509524d6c5ca930526220ff443689770faa347498d8455267e4ce4191817982ce103c056d27318c100ae30a82e509524d6c3ea8d3d128e00ac56b855f017a08b49a7402b8c2a0b94254935b260a4c4441b8aff0f761ee44a387d51a7a49d468e84d307fa088c11681670a5e0a8499b84e701ca1d0c3a680b923b21a4c24081b303720e441c7817902f600ac0568fb6985318341488c288a93100c2a446598cb21d0a648c323131930f6177809101623242550c2b726c51c9e14c8af913a60a4c11a83fb0bfe03dc61e929f10ce2a840488455016212b4124872708754d5e51c9356a67b0e3499e538f85f6182c25b538d95ae26f4511816b26a614b40af8b26a71714b4194845f13191dd636d8774a7132f5c5bc869117311b661c686d88e032f5c4bd84d3148a2f0438089dca70b25ac4ab938512b54e069c08ad6a70f0244072929ea70b259c3ff938388aa1a429c0cae326e2115441b537f96d20c9c598537d94822f4c4ec8bbd0e0305ac11a83ff0bfe1c04964537b89a628245778ae315fe267c55e83ff0bfe05ac11a852d0ac21d0c660537988d647c2927c51d0a6a289459d924f0a254cbe2048aef15964cb48f9932ea69f28245718aff106e14bc111934ea6ef466c27b53758bfe4dce11a8700a6e32bbc3488acaa463015c918536f894e029494f4a3985ca03dc8e082410dae28e236dc2350bfe1b6a9b6c40108ce4dae05c8448a6d3119c5ee492982d224a29b3c4a926b54d9615b868ca6c7029412f5361812205841314c2988ce30a45ee832326bf0244510535d864613aa9adc56d0e414d662698546a6af30f425180f715424aae955849aa66b03dc99a53558d361d329a9d2c919ba33029a8c16b1a11499693281b8a69f02c47db534d8a6a26329a5c08302694d26360868aa68f12a423580a518754d160bf8506a68747749a0c3eb09ed2e6e5cd843aa67f4ab427c83e709894cf64f4933b9a76151299cc4a900ae0f1a99bc23f266b0b948e053338a36310a998c16b25cd23d647a92d2a65f134c11f8d3d05ca4cbc25380a504c64a7c0b080e525a6060c3a184eb06460c9c1fa85e10a3a1444560532f8a6a2ada996c4d3047e0b9425380a504c64a7c0b080e509ce4b4c3a14691871a0cac91691a50e3e0394338869123794cae25380a508564ca600e8262a64f047c31453258572)) (q (ReplayFast.packedGroup 6 0x472e27985e304b9471e0e484f4a33310fc2f3508f80c6169a69dc4051a7538268478e08a3274424714819521b120164028b26a21b299417b8a12a14f0994131823d057d4276866908b031e386a4c4c989172d30f65bc838d17ad30a661e8c28a11f06840c58df2a10f0294132506b9c3a44040ca90d09f77179414449f585e60bd44fa482d85e220b27dac8651f4312c442f4e09a16e1eac7044f6d9eda3e4614d82b1103d3db650982a11081280e52a82f71405384e17a82f313fd31a663481b1035a066c6f84db38ad218443144d3d979242dc0ce8e089a77128c24a4d25846e08d44fc4c5982fe471a61ec2a7055a2c02614c9db0566267a5e5c17f17f12f260cb81af1be52ec62b481c71737156c27a83e907452e260278200853f0ab414f4b73824618a256ac645232520ce56a845315aa11844194ad595aa116c4184b69975221fc22a8bca9453479c12346538bfe0ffc1c684b10ca628a255ccab9140202c44174b5581ee126a371c4d10dc5150e835908f0a86421a592c4d30a892b9e28d8c16945312c45144aa187fa0fec5d84a8b846a4d4251cc3010ab928a61ff91ca8eeb0cac3ba4a2781323492056c0ad245923d69aa81e4899b018c2664705a40e1c123bac32916491b8e2ff9373258d1ace1fe83ff17110b3625384268533219c22d8bb680570b3414c802b1245181669d9198859b00ac16692988c071acc12342cd8c060b3430286e31115180e0158603047e276c4bc86e305991c0697e87a488ff151469d847e8dc7180c2f2823302d6090401592c3094e091c362864f18c20c8c54546058c0608fc47a460380564a6416693350c06129c2f6802b05ca134c38086470c5a4a0c4a38aef0bf205ac98f838d0dc6100469e91c125861812371c64715de1b8c57183ff0ee91c0626982cd266a180c25385ed00560b944bc816b17aa18b494185f916ee0e3438084011a7a4704709860581ca1812380cbd509a62efc37183ff0e01269e2b68331078925ae38c841092bb03dc16c460380564a64166895d005625ac9408603089e134c25385ed0c8e0b9405282631846109c0b083f909ce1d0c8ec89a6944b116c43849a785ca4704072802b25062bbc2fc9199263d25ae26982cd12ba00ac940802b05ca0294131816104be0a4432392eb141217d42998a2909cd257601589db0c5a00ac17282cd014a4c82302c9570e5e1d8430249578d6e1b0c1278247012217349ae83f48dc718b4371928291eb00ac940489781623e423b5c46517b91816302847e8e63225c3a142cd80560b3431646918ada0f3a166c2cd0532244c166829900562fc2166c2cd11161dac39882cd0d221b5c01582e52532191c94084d315de05ac1fe8ae70eeb282496185f5134d1dae39882cd0d221b5c11f85ef00560b9494c92830c8e134c2fc8aef263e4dc41fe832b0c0613943a191d918b24702398c02b15590b3634886d700562e5c5ea92cf059a00ac5ff84d305ca1dac4ed91dd09ee15e425691cf01ca11f439787310d8619c45aa8bc90a8d1dae2f7925301ca4a0c8ee85f90af24cf498f42cd80562ffc2698b970d221b5c96789790602290c16689db02d62d5411a86c50d7e158432785fd1d1e4a0c5fc872d16ed0b360158bff172e1a4436b8bd512f20b942f792830bf24c7c1c6832b261e03944f4872f0e621adc166472d8ada3412355c6ab0cc91c9e26184f88d2300ac348929925062ab494084d30e4e4b0c396864723b6251c5718a0902d60fec4d3472d977e0fec380472785ca307c07b86e28e03290c9ba8b548dc70c0494791dd0b2e1312348c02b05ca17bc11f930525324a0c2fc931f155a1b8c3238bd5177e1a4422a886e8dc72bf4571923726e11aee3a2871b19824d8420845f98ada23da2afc5f90bfe2f022a4cca308250e469918c6084df08d414b8914849349cc747402b853200ac8378d3d04924db4015829915f219245f7824902be2ce430a82e526ce2dbc5c78325068a2fb451c8bcd071a41bc957897310ce0884016910d257238b2124c02b053218541728af90c922fbc9b38b6f20de34f451d8bb70722129c2a489d30abe2f349bb82ef07fe08d414c8af9052617fc5f68867016209bc36686c10e5a09249c391988abf00ac14c906f1a7a28ec2a489d3046a2be41498391094e2edc2ff80f70ed6219c61e929e8a9300ac14c906f15f219245f7839123e62ce45db861505ca4d9c5b78d3d147625cc5f6936f10ce02f407b80b1044200b45e692af071a3ed495c8db2872300ac14c8bb715f241bc69e8a3b171e0e444e98293046a24544334391853200ac83782e507224ddc177861515f219245f7936716de2fb45e6838d255e2edc5c783fb1a7a28ec4b9823f2382219c05e87f901ca0a74058822125a63ed437187190456021418d8411019a36ca1c8c02b05322edc5c7906f1a7a28ec25193050e4d05e62c9850c80570a6401581790a9228e41c88d2b037e38140af81690abe129c614455fa5361f5469587db068a0ff4195838d18c21d0c8ec847b095a039c195838d02ea42722a4c179005617a414c82e50c2a152425386290aee0e449ab8d2b253606fc2638e05071a039c8f981750d76190c513855f16851aee5718b0302d212c485346b399ba31822afc535215115260bc802b05ca0e449ab8d2b0fb64a6c0df83fd071a157c12085488abf) (q (ReplayFast.packedGroup 6 0x6bc0d4905499f70f6c67d41c1a3ce07046cb53fb884212ba794c5a70b793a660848e989b7736ec79453f989b246529fbce5309c639726edcddb1bad4fd60838150a7e748d41a653f1880a0c62974c57125d130ee2358c3aa5c7189c31292e2995715c465553ef8ae213c29f6c56f0e411b6e1ff838d0db61d842a25201894a0cf49008bac95bb014c2ba8adc998f15cc1a18cc685ab0b542f353eb897e13e29f4c313003222ba9f3c64514814f961da88fa9aaf30fc6ab8d66a6ab07949aa84ea9aaf0d846ab53e3892213129f0c9d302ce24824b9c16902ca25ca9efc5cd048d035e32b875681ab4f7c06a80d101ae17a42f782c1198a1c0c61553dfa76e17a443753dd858234d29edd3bd10d14f662689207a40e13929ebcb2701362352375d2150dd51b9e03a86e6a7ab17a42f685ef165a26c404d88dca75f039c24a44c389861dca478c8f10132226a934d3af0b75467604283869f6b3ed4438447f88fe0e348ce85cb24d111fe1c6847ea7a715a426e855aa68b17f49a253d18ac64f3e2c785baa79b224c1d253cb85aa20946a153c989ba16642ad53c7809e08129e2c5ed05d61e029e1c169052a08d468453c1891a0eaa9dfc5791a014ef69de931685030a040c153bda7724eee9db886ea773164c2ae868d2447488c28953b78c8e20da9dac57302de467a9d9c57309e54ec6252833d08494ebe1f592cc83ef0e7c0fb53ad87d60f9c45a53ab8b32143a586c4050745297e0bf823b04d9252e4a58b0d037a297a791d3ab1e4637aa9d5d3ab032a063c84053aba0ca068486053a9a14e0b02011c0210046009c6d853a78346062c70053a58bda184c24f862899570ccc6559341801e12ba32cc3fd09a60cac272838d0cb14ce600d84249faf0ffc65c4f3d87d6168a797cf3d1e5e04247eb526b8ae212ba880c4a707e941d6200926a9fb7163445a4f3d82163cba73fc10b020a39fa5d2d11f0a02430a589cbc710f211545d24a0d9626297c17b8a0c9e77167c9a085a0833f17f40bf93388327067c79d81932202062c8684f3b9e76068c0c890b69e7741d40cb9056833f067c0d681a7033641520cfc193031a067c86047ab98d21eaa0c9d08120ca064c8464f33894a10aa750c32709c93a1e7438109020a3a82743ce8702163f6a794cf291cbd3c867908e549e5b399479681071e813c9e79381071e753ca679e81071e513c8679081071e653cbe74e81051d05305e7a18e69020e3cba29cc539182d3f8e08581091fc5278e0b2816713c514e629385330a72302260bcc171822148c6054c178a3a14bc60b53a38a6a30429d0c1951d914e7e1f3849107453c760638f1ca73b11dc07d52d3805a368a789c23b0591362e0678d8a9b2b3c4c9698d949b17052c0658d8b01a53a0601c80371d0118de31b866ea73715cc278539982fe24029cbc1a91b254e565818909029e21c29c9c35d07e14dc62b29370a72318942e14955873e2552754c0991d514e3604d8cd2a717127c925538987a60fca9c3c2e104c5313e0528c4ea70b17844c28496a707184c2518720a5a34b4420a538187ce0e8a9bfc7ff08c2256a9bec4a5079d12ce25982fa9ed33da42c88348a6f7046c07d53798aaa30d492980e6a58f0234082807101de4b1c0175245875e49129bac08d026e03ba107c13d041d103618e8357081a0cb247dd21111f601829b9c5550b453c4e06680c71e254dc626d855aa6df163c2ad5247893e491a9b6c1690c054d9e26e8a4ca6c74734086536185ca0b629aec55507494d5e53e802aa69f0cdc326534d880a12fc2265347818603046ea533f8bc60a3299ec14f1f194ce611d82f104d94cde3a2875f18864d640b081bb03f94cd62c781eea65f02c47d84a2d85c628b2996d20108594cae52681c715b529362b48a4c85ff050417f47c781821f1a932c4ad24c92d562518b54934f12944d352a985d24aa278dc60f19e930d62aa81d0975b15c45d647a78ace1e9a470c06b11c122be1708f1a8793127c61a43c78792188c1e347c7827202d2373c36d005d1a1e06387c706c21a1c3738005115d4c960a791dea6431d14276531b8ad63412989c09b24bd4c3e1738628a60f165c0325305873612528efc3fd012e10448ef91eea5f3169c2dd52eb80c6168a969c0cd018236aa963d2190cb9205e1798816a25f100c08047d385d615ac25487d2963f006409a4a4f949e2c7a895d0ad1c92063c873510d937a48b44e750ed856a210a6cbc1bd03bd034e0658dc901a6365a875c1bd23ce34e669c8546a0e30e9c96f910c9dbf0b0483a47858d3a1e143034ed7867a0f3a768d11d225618cc89747bd8f7a43ac76881db20d93ae675c90ed1dbe076483e4eb99d7207540ed8ed69d733ae40eb907092570bd4179892a888b11d422252c3837a0b1a95ec4db17c149d687e8ee303b6420a933d08f04553e5e2b584f297bf178c5ef4f1b847e097a6dbc5e309e536866db8f411b42031c78d4dd382fe2e4205ac08b016936de6e98db7019a3e5a6e9c0c10186374a932c3dd0f15493e00b84aea46f4adc0014ab381760a32527cab305e2293a8e3c4db0ad6471a708c23d0bcd2e36708910f06b6444a4c2c6b509351ace3598985171944367b483a69c27384c8864e09a4da170a4f7c2f313dd1eae7048ddd0f56415a8f3c16524b9476e8bb8fd92309473e1af83791c2d) (ReplayFast.packedGroup 6 0x2a9e72c827f1c9d2a360c28e548df70d5452446198a0239a20d3c31d154e069c42c8e5700f616d430c83e91cc231bc54692448c33020c03241a78022397418e8083154e39ac4c484fd18a616ac72b86fb001e186472993f70a7e069c3008e5904621e1c9d44c3f80f616d41fb4aa786c20d546b98a4980223972506c3e926b927ee1f393c0931306bc0d18d73001e394a4a8c8591ca124fe98385be900b2014718836122b920161aa835b1c8511764c4880508ba118c42949339e5e33aa496ca0d154e0bc4524492b941a0bd417989fa905b20b4496893505ee2542416c92b12660bc449f4821902e20b44214817902e2082527ce13149d30c650482f714b524766748cdf076a3142440d37f12f11ff63fe891d110e0264440491d812a025c48e47fd8ffa1f7c04d87fa96c30ffc99d49b598ba3dea426c84d1f060ecc731484d876a0ebc73046e98dd241a4105906c8dd3081c108907683d307a461f85e90bde0b04006861f0bd617b42f7856f10fa31f40078cd90022002c3bd86e91a6a34bc1e784e3076a2d844268099136925861ea835d07ed235e2f785e9058121f62f485ef185107a60f485e90bde0b0461481a91a6907a661881e90ef621f42ea822903a616a400e88d7076a1ba62f485ef0dd1235e03a85b70cde18e41f983d100c921f62f485ef058230a4697477b8bd217bc1608c2918b51ba61608c291a4d17562f485ef058230a466c41e990fa07cc0148ce106c233c400b838303d231142f585ed0bde4f5429988d683d307cc67082290baa1ba443e896107aa07a466a80210bb2040c08a8125194a0b7463b808d0ef6336c983830690fb07cc67446e983e601d467445d58baa01c40348cbf10fa31322eacc310baa074c6248c63003a332c62f8d6f0dd2042c00c8c8298c732fc66f8c5118c61ba4085801b18ed31262ea81f3002e337a2eac5a91ace17540f98ce906da318c01786bd0cc61c4c6248c6f19c931260f98c6319d216a431c86ed19de0f9c62480590745312623b849118923292631c5e90bde35fa624c137258e31160098c768bab359c191861f0ade16a41e78c8518ce31441b681e71ade00bc33186390dda31ac2ea83eb18de318c1d184770922312409b92c700323112637c3af271117562ea8c6f0ab60f6435a83f3075e318a642c1d3186217a42f78c8519d21e3433486bd005e35fe06c927a990b35bc01786e90cba042c33380190f1a32126b7c0cd0032355a6b3c5e90bde0b046148cc49aaf17a42f782c1185231f26a8c07506ee0fdc6a3d293005d30e60b48bf0986727ac1f94c31986230cc6b38d471aa20d9c0088c38986717a42f782c118660dcc2f485ef185234d2619cc33187f17a42f782c1185230aa619c353045200ca618c35318620dac1b68c93187d30c6618800b1aae0d7c1bc8c32986315bc2dd83530c3e17ac2f6822918620d141e58d4b87d20192618c3531a960de40198c309ac700141a548eb91d64234868818f1c3923ae475819d03223772475d057035237ca0d2c1a520ca06c46eb41a5834a069c70048958fe223ac04c88949a7b34f46b18d7f032e35ea6b1c19d035e3afa69ecee127423622634cc691a7a41aa576c48701f9205e40b88188f831f046b78dd495c32f7c0ba4a83832206746f64a7b94f640340ce8dc294f706a40c88dc4946b0bcc17a89f89457358c5158da3032a3d62515cf51032e364a242cf23090a41546ed49ef85ea27ba399ca2b14f60bc45704591950628d41788aec890b3c8c0d181a9032237c2069c0e90e65018603084848197032c0698d8b1b1e03146d24485a7a20e665a183638c862af2030d4090022158c2dd858d090a36d4030835f06ce0d8ca04859127a21504a0681851bfa1404a05842f0992007423b925907320d141cf8e3ea817158c2dd859127a2132a6dad411090a502c1b3835f1b69502ea08848528160d846dc54118ac616ec24283630b224f4422084ca80c3158c2dd85910b8612141b19409259a502c1b08dd527a2018471491b301020c24a068d8904ce007400d92591b460d141d688fa80c3158c2dd858d090a502c1b0806104d2503e0c28e0080c3158c2e185bb0b1a12142c89409259a502c1b08dd5027201e41ea8027030a380410a80650102362401a801b2472368c3428060a817391c2b185bb0b1a50240c290e3003a063c8555409890a50243d491d322c20d6c72351d386c20d5471943638dbe00448e9836306b20d7c8ae51d3a3a645841ab9182a3a70d541ae9162890b12142b185bb281238ec8e9858d1c76061486f801d031e4292a04c5631926170a242c5630b86324c242516d86d645b2649c085006512162b185bb0b224f4436f940b1c6a0dac71584c90ac64f442e185bb0b2212146498491236a132c040846707964af41a24c9399260e7c69f940d17c20d12649c49b192633342374485883a1324250940906890ef61de84852701502e1bc940b23a5503623384caa817158c2dd858d030a437400e818f2145502600e9258a80f39141b3916e82f317840bc4f2d87fa025c2084ab195623cb283ac33720e950162d084f8a6770e3499d847aa80715b42dd4f51833a06bc7a8540183b2075c7a451a18aea46829ffc5e30a193f461b391d29e3f053c04a8f3499a3334478f4e979d2e3f440848f30a7fb053c04a8f30a3cf053c18d5055833a)))) (q (q (ReplayFast.packedGroup 6 0x470a718c2eb27d938b611d8cb49c2713449a24e038656344c64fcc9f0e3d37c6294817f21bd37b612d80a89bbb026c20a410d813604326edc4e719ba364a6e2c289017122d6260875c872f166445a83970ad207226dad2690b8511462288b2710a611645c34da5894a10926c9c2370499362e0c2828c9aff406c7d480c71be535ce15b876e8d2f03a40a782f123de1a5c7894d4f88024ce45ee4cfb8ace23da677c5651afd09b62fe826c98bf0bbc62f4cdf84761dc21f9c3d507e518de19686370085334e0b587450d824f7c2734ca1894e04d409582e5225d23ee7a790151d763e8c85490ab076223ea0cdc18f0352436a0c6c19b03191a1e1ea8686987b16e43144c25888202fa45ec095013222f2514c4d10bf617423d3c23714511a7e26d86fb0ae235fc3d381eb0d3d3046199926a9383146461248959c5e0ec4716485799fa3f12407c89510ae025c04d880e90af215c04a89c095cf026c4fe4ac9879e12841d583c6942f0c0c27b48eb8422085480b489d85e20bdc564420f86e2083c9288cda81db0f740764707803200540994537807633ea06bca5f01ae4d121ddc54719420b1a1dbd28b180e0edc2338bc0876f12945bc83b70c5a11ac1cc43b79802127c25283b707762f5a06ec095052e03749a48cd28a630adc8f543bb871a2fec1a3939502ae0ea482243b798021074252849f0c46346c61e8bf3064e14c41db83bb07de00f460285bb02ae16541d39395113914c626987070d6e14d4750452582d214cc50b41ab8bde337c34641a593ea28120cdc8eb033606920ccc1ab0a6e066429885251811066629b8ae71821063647581a5033206346f54ae789c214dc5734c5d82d231741274ceb873e1d6247ac8f509cd33962b481c705c6080a670c4a526b5332e2b18675003a1d6a541ca8321d242c40c78e4c95072a0c70181a920cd271605089c4990b0cac9b64c7d8b1e4772617c611185d127624e84af0bc618941314c6f86561392635c33f245d317e0dd82c698bb33742744c5b82d2342260dc2e71835314e2ba81fb040a189c1718c35079531461d583ca938b05b406c49bba3f60b5a477c0970132224244cc8ef012e026444c48ef91de02544e2488f911e239404a89ba911f025c04c888e989348cc6248461170d0d361f3806483ab0d347708ebb03aa3b62624d233177d24be497886e951b0904080492f925e214a539c5eb1e29292620093b09313026c4b0cd610829254630984a1104717bc987482186623cca40bc2e914e51e6e2298d128f0315a40e384f48edb029c4ef80d88df70e7c3b146ad82da029c131469fa392072a30cc2e50c2a17b43c0452b87ae0524356451f902e208417a82f710450d361a690ef03b242021a6c1db03ae41ca187c0790ed906c625083ce8357147c3cd852b16b1069e21b8f84827f353c08040b3834e35cc05986fb0362395206cc23f270d02ce0d38d730166332c72a40b38306396c37d8e55034e35cc73180b319d6395a059c34d034e35cc06c8e4f04ce021c0598e5081b3036409f8e5481b3397c06c92151cc602ec21781a71ae60d841ea8619069d04fe06c92151cc602ec21781a71ae6061427d8e5f18a204fa06cc6fb1caa060c1a681ab010e394437d8e550d3e019c0d38d73050e09fc06c8c5b1cb6396418781528df7069c6658d728357395c6298e57034e35cc05c827f035639621e8d23503fd0d361a681a719dd0d3672b8e6907a213ec1a643d1834e35cc0ce81a91caa394c032818307a2338400e8e5d1cbe22c406c8950869b069c6b9819d1519069e0d384fb069a262472b434d9cc60d340d384fb1cbe25847358e6907aa0d7c03283e90df63984389832127e50d3673480851cae398c72f835f07aa069c27d8c3f0e2648d40ff8a48834f39a40c28e55034e018c67241a79cbe39a40c28e550a02258473581a71ca231246298e57154e398c0328e6107aa0d7c1f583211cce0d348d486ec98a739540cb8e689893397c73481851caa14044c48c531cad262672f89611cd639a45538e631cc232141ea835f06420d3491a871307e2004462e49619cd231f47318e5f1cd2262472b808506be16ac64283e300ca312462f8e5d06fa39944b08713246a0d341a78321086231ac7304c5f9cbe312473489891cae0214032835f0b5632140d38e5103fe317c91a8e670e260f9c6378e60989339a44c48c4899bf09442f34aa787d22a220ffc3d506aa07fa37dc3d50df6337a06cc0c701b22a9a6bfc4db085906c60c181b11cd135be2b48204990304f46404d6787ce4f8a266c635099933be6b98ceb835e39a2674c641097133960cb819d1cae2a246b94ce1990a398a66cc185189b142c2f3463b8c7612e2370c13d189902ce0a280c719b2196c90a86810166001472f927f0dc133666428cd9005d317e72f8c5f09fa39a262fce5f063a0f541a9834d246a1c4c62f86ec99bf30fc7344cdb80e2036c0174cd986f239a266ac6490dd9321603a80791909332e0ce8e68997f0d543a94ca589ba15542874c859ca2069c6b94c83886e0d3a63ec4fd1cbd09ce2468273278106c613d81b11cb131ae1f38e6698cf0b9c8f54c6387a60c7c1ca4c5f8b5639a20d3ce69001e398c7298e5f034e292262dc1390276393c1438e5a98a716d47314c519cc60f5472f4c4d87ae469a624cc931cad311601c82112471) (ReplayFast.packedGroup 6 0xed47e550b1920a053c43650a9807200ec87b5073823218a233ccb090a662c6a1ecc3d90cf141b600d842c98b30a6c62c4f1384f64772769c3471b7526ee4dd82de990332fc45cc9390f19050e01b8142911f0f4c03c8c8124251ac6358888f117111f6268816908f93aae8f686068e1317b4384492981ce2a1a409c16712511fd644c87f50136204a750d40101653a0609f812a9aef3f745a04bad807200d47694a6fa4de06e2455c573067622aa47ac22102ce23d2524c32b0f9e31ba4e3d2bf079523c60b482c90917147424548c7a75a1312354c1690a5e1e9a25ec51b09a23a8223ec51d09d10f369d885e117590b261538d7683e30bac483414d85d60b240a68907059212f40a683cd14920b9c1718a9b18521aa45ea80e924be1afc36386d10ce646b418a91ee829b12f417582e305ce07c465b83cd1492074c0a68bcf11f22e2c04d8157015221940a78eab02be2cc20a6ccb7029a2a544598a770136055c0548827029e057c7558a68829b053447387dd0fda0aa44e3845f02be23520a6c0e9029a231c42982a911e10536074842f07fa026c153810d2626053435f86c723b21b44339867713d211f47408a6f08260f741d98f1309761cdc33243cd94920b2425e82eb05c6189c3128a5b15de230c58080e9196e2b5c0af83cd26263ca61558836879b026c1fe86bf0d8e4764339867713d229bc209838b007a0c8c1e68f289ac347542278d610d1941a6268816920cb14746ed4fe390164c044de4eab8a523d0a524c2eb05ce292472cc99f1bdb4b2c4484c51931232640cf4a499fc612f417382eb05c6475465b844f132a22444e789bd23be202a466c46714911466313862518a107c617381f125020b240f88b01059207c41718a9b0a320bac25e82c903e223345ea886f1bda0aa492f48cd859207c428c86a9812a21ba2e3c649172907c63fc86a903e214642e38627119a3964048809b012a4da44184e59996e1a346b08ad6919b171c28c86a903e20bac4668ded054e497a6f6c0e90d7e1b1c36886731d0247bc9ca8d1b829e4ef264dc6491481233628c81f10c4e024404d809526d2214a354c2e30c4a296c3248a991a0a31e20f8c2e705c626540af82e713560b9c4cf82e705d614642e386a90c4a274c8cf8cb703e237b4007815710163aac0a790268d531fe44cf8cb70a6a03a44de83fd065226448d289d7071639645a945c7897a2bbc0af8519097a0b9c17192bb139e171c04a814f150a2cc492f802d0d8e19543fc80e28b8f12f4432451985920bac17382e30c4a230c4598891120e057c46a87ed055200b428c88ff233e346c65b91d502c20c8c473844f11de105228cc23702d214d492e8d090d8a240c35481b9036a08940bb922712090b2617592a10c8e14648349065119a12f41738aef01d214f457792890592118c41b42c98c0230a411b925f0f0a1afc2e391d90da211f497782c88f0b1e1492f45198a32191c55e84bd15de189c83a8ad707fa41a417588c301d2419446692e3159641b492f86bf0d8e4764339867713d2326c088506d8c020b9c6144519922618948368625119a419483485190c8e2bec26881691bb5146628c906d0c8e2bea836c6010c5a41ae6829282a0d30b8c833c64714b529b64f78a6ca0cb18047f1c2e725013aae4de88ef10153a4e7f18eab020a3a4a82ac8bb012a20ba62fc59923ba317c9e948cd85d6191c173860125024a8404a8836821b03a498991cd021922ae0b884ae8d631ac4447c8ab119a0bdc44f4851911e214404d88089ac30a444e3cd6123c523c692f814f26c5205640a88f1012e02544e3481590ba1fdc04d8814897b0b8c1758f83097a18b2789c06b008926261788f1291570bcc17888aa897b0bac1718f8305c60b9c17584bd196e1f6c702929118f2026c0af89890d1a0a4492f86c70cee3ca43fc8ddc9313057c32192d713124116154887093131fe44c44f29a5e62b2a25ec2eb05ce0b8c312815f196e1a348ea8291089e12f43ed8e0507323ca4948898918f13f6e3218a9c9e530c8c1948d1b20dd12f67ed84bd0c4a1f549628f28a04f3d0c6c781af1e693e667a193471f31405e2f18d8a9fb7101417582e301f225527e2c23718b536fe7f98fed032a36fa7dcc27908913e0e3138f509ed3053c4594f5181f2492a791c4bf142d3c567b2902701823ee2108c215042242ca6c9cafd1206053c4354415882a328c6c9424d9946093275fc58f27d53a0617991ac9cab03e424d4e3f826e39521cbc4dd072d33ee67d8e3e876f129c1db4c8387c2320a735c35f23a5067e14d819e9cd306849d34e678ac63da23e4c1950f9136361ed8d8c98c70ebc6314cbf87aa32fa4a8c57512a11ab617386ac9877129461d4e6589ba4eaa731c069005d39861f493729cbf04149ba4e5d8ac64dba609c46518252a1e24f8a869cb7044c07d475b8aca1d6a72cc5631fb5395e01a8e809c2315bc4cb47c984361f225e4c5ef1c2106b60d68bc89cab01ac9fa4e378152006c1e44c9f892246da402c55503950dc61b8880506ca0d741ab8e2e86e338dc64f837106d238d264fd15506ee38aa229c4d10a32114c64f4e53860615726a7c4671a9d394625193569c9f15bc9e24e4d853a0bc47164e3f9c7e00aa721c4bf09ee481468f4e3f8aea23da65ac2ef1969297e2fe8a5e8ee713043b94c9f993e)) (q (ReplayFast.packedGroup 6 0x2cbc14e82f1131232647164cdd810208c2646c16913311c161fd8704821b0434593405d8102017261bc4d1156f00fc47a4a398ade25ae96285c2821b043455e447d99ba11f2086ca910ff204320bdc74d0d26469a086ca910bd22cfc0868ab702f615b467d8b39135634149eb8b3b186e28e426889ab27ae2cc44b583fd0e3e4a943278a19060231f459e81690a3a330261bcb2f07f605a49104a39897e128475f8405275d25ae4d58b3127ae478a0bdcab715222cfc0868b3913562c840bd8a3912d61b5c25f88d527ae4a3c6ee8a190e461a74685496b92d62ce251ccb2f1a2605a438f87230c9e1a7491992c914712ade0868b3f1522183c1708c370ada4d6c68284a1191a130c032918312a62ce459d8b3102ce088428e8c9d07fa1d2c3a686770d262adc8c58a18a30715b417092c500a605b41024c8d986e2cfc3078a91021a0b849ad84a10ada341411f937705de0c0459c8b3b16622cbc50c83fd23062cf416ec58f05ba13e464684c4a3070a6c28e817f0d761b3413580b1108d323603192df127d30de59f8a91021a0b842f48b39164205ec97291f9186e460c46a8953167a00fc0b38c8ca3f31b5c4b5d3d112d5460e75f84ab185d30de170860f27da12ac25f8405251e1e924b5c96b164129362c781c7186d28e650c8a3916750b762c78a4d038e178c3ac82dd1ace13e2897c56f1a0941963a8934496570cac5958d129a231d7c3a84c8d8442134c9aa4c378eba13e24c6c5631a090c6611f8301186d07b645780d903da2ecc15f42a999660aa48fc410d931a2cfc08687731a2212846468405097e3afc07c83a5063134464c6810d1ea232369728a90931b2c9c59f8a91021a29a459c860f094638c455e8953191a2cf4551898d16761cb4590498d82ce08844c68e8e991b128c2b18ebf0e16341459789ab07f628a245ac56d0b1e22d45a48b4da58a16fa5a4c1c919d52d1e02e80810b7d22ee2c784f88e1717bc1748c2e8e0b13442fd8704877706f41dd42f984fa02fa140c3d707e10436593828105f229a45988abd11aa26ac086884685f30a045488b3f14d24d947298b3107fa2ce43858ac1140222ec268823b0bfa05fc28e8d3325fe0be2385cb3b07fa13445a380e9143208ec2fe870b13112d1e450823b0bfa07e40cf4b3581d23142140ca910bd20a0459f856d0c1e35c48d08a69167226ac4a9816b1a0a2cd2514c237167628a45974b359676211c268809920c928a6164869d1451229e45382c8849b0ff404c824d12192c8e2f18adb83923972562c60f234207a468881d10c1e46840f4856d19190436154814f02192afe4c68cc0956f311c97d853085030a045904aa3993a059c110898da3061d32140cb2715220a0459c93d112d72cc41cb8b3c8ebb4e043ac44e5871a30b2140c281164511ee048896a85030a0456d440f87f62632140caa3158a0a0455b8397871a0cac1fe91d5089e48b438f87190ce2476459292ff08f50a0659e82810a2a0e5c5918ab705022b141fc8aa3065613945a691d5089e2cac20744e589ca2afa28ac3a3225e1d72140cac50a2a1374140451596462adc5628aa3065614545a38b348a2b2afc5628aa309cb0cac27242818c1e17a42f385990a2a0a048ee4b47969a4754227922d16571c7c327923289cb4754227922d0e3e193c272864915812c8e591864915692b6e59a8abf8c922aea55bcb2b0c922ada551cb470c922afa37fc5e304821bfc2ad495592aa2a8c1cf856305a60fb48d9804d242d1d060e38adb0f011bee00b801307e9126624c82d312a912662b3839f0df60fb426e874083ef2a8c0fb85e109311a7e1a0869e965b0b946b4449989420e7c37d8c7109311dd659687751691360e2cc93668de7158c6464447897e111a336c1d902ba010433686f2912b22546c1432d863a0cb28e5c16f0ae6472a937c16f040949ae2b68708a4d30fec66f5213a426098a928c0a5102e1794880524b832a3ec2924cc2f005549167d580c71be9079601f81e4a4671474057522f814a440260ec49f1839487e53d90151baa063c80f4d3d8f82042c69e521988ee0e8a909c5e507e932f63a286c127be32f20a8c13d02a1480e05282e92202179412f51fb8ade208a6ffc1a11bfd1396268851709c947be00d92eca3db100c07d40d387fe034a605c63f076d2d3e8f68c0b0a6a2d3a8f6c5290a3a2d22735ce6b1c8e487c8b851bf8bc64652735d1bf1cd638ea8e9c18524e147362b8833d094a480a8e4c17f1c0146a60bf85291c01469e28e918a9d4f129c2154e7d860231f24b9c97327c1334673e8cd09d2f3a5c08481071e7d3a5e05981051d4d23e647c88f30962242273ece970216041473e4937a0a23c2c49b8f86a34b3bbc0859032a3071a6c6cb4b5996b214cc924853d168d2d668c193a316b1460e2979248a2eb04ac0158100a2db0d648b65163a2c645d41aa9182958b46945628645158d4696323864916b11bae1da8355063a07fc375832e917322e40ff4e8b806a00ec745512f891a4e021f1c3e3069d43de3468470a1df0b8c16b4fcb970614bc5bd4c49844208944c349eb87a60ec41f889eb0089281601c803500763b52497c2f714c522a6624892e8dbb1b7414d82a315d51b7651982b314090bfe0a082ff058a1b7490c80f0913f22a444f82a3119522a614d82b31151215e67e88571cee) (q (ReplayFast.packedGroup 6 0x480e4a3802b241e480c9a8899e88c34edc2fa84610c022ab432385f508c6116c152844f0c022b8c55e8755159618b4941924d0ade34142618aef15f60e9c1c682bf030e294295ac46115ad480e11a9338a0eb2b8c83a8abc8beb17d44f051b782d24b9a2fac5f5257d468e12385c90c0d421e0a7890492d308844b44945844625122fac5f511d11ece019800b001a4d2a2fac6470bea180415f862d2636061c3d948bda36e039a418d1a3117a20c2528c17f2191216e843801d240517d6489864710b617d429382a30c0e1dfc3a28cc102ce251a42dc85b05ce17d430082bf0a4e0a8c303877f0e8a33040b090a70626294248dc56f045207440fe489982d2059c48d485b8a4e17d414f86070efe1b043009281122605a495a47f58fea226442d53398476264a417c60f105d2b4e31f8ad2a657183c8fd52018ae613cc2f192a8a38b183c7274fd1814e48025a7c343095d23fe47f91c515f12cb62b68fd08903185459643d989022d3a03dc07b07b112ee1eb84ba84e70f9c1394e8b80f24caa343c0710d0d335e14b8cd68e830b8c3a04537806e3a2a06bc5fd01ad14960138536855b0ab4292430f827a0c3a25dc13d09754cae1ea9392a5c705cc9715313a25a44d41aa913ea41f02949074b3b80b2006c1e7453d96760e9407c853ca61f015c00f508785d2421a980c003236e113297dc5e525f54bfe1ff8cdea5f7029c635481d85c217bc157925309ee4f2c8ee46f78dee179a15ac2a3056a207233cc6450cf14bce41285e692a719144a951cb866212942ba912580b20f3a7e9c46517d13c8619b86509d331854892492d85ce0afc8e5492b925624b273fcf211cfe3a647e943338ad630441998015159128c62f88a3099730ff465c4ba18ada12941988ba1079d4bbe232840126d54b8e17480a104c94b5e0508262942b0acc1518a148a1f164c28752cb84ba006412f52c794fe116c41352bf8c8e2822518c5f30bea28c2944c03f251122fe04d88bea54b16542e051cf8aea1c227e8c4a507951ea67e887a91c560dac71a5131a39e38641b39130a513025c059527f8c7e291293dc30113752a3605d8a8d051d49be1758a72939717cc2f889caa4931c0c0058134963f17cc2f8864715c9298e3238a6294370c040c28a1a9573005458f452791d24a2c55c931b0a4d488613e84f68a4f191c2938afaa3f32ac495051e392664a828d3c33d27dd460e2b9926ea0d3180461450559202053c43446b58d6a039a5efc5e317bd3cde0078011095d2f7e5ef84f29bb7135499d4c8d802e002c1c44c478a8a15e48ee4b3d8802113229ed24707ce2cea1bfc46506fd1206299853d09012cee201849f1ca92cce69d80f927e12cbe00b81349587158c2c685ba957717b430984030bcd2ae6300853312450cd619a8059078d2ad600d838294db0b9c0b6826314a3004c70842858bca0a142264a29829a080a512cd2d0c59286e11e8d36940302540a78f3693df07f400a820093534ce42134999944a2f0233cc6470cf1254e32389a491b719145f748d985c64caa469c1951b7122860c78db8913b21145a04897966212c459748458c7e04345a1482f8ada35c2165c2cb14020b2c44e8a50859729b417889ef14350a7611d81bd059504365488b3f021a20bc14e83010aba32dc3b6c241060202ec18cc185051d0b769478c4724ee0c6214eca91021a0b748f88467021a2cfc41782dd0c1e0a7216ec10d105e1db4548810d196e20bc59f810d0c1e0b7414ec0bf224a2af40ab82b9053a225c46a42dd908a20bc59f810d0c1e0b8411f912501f647042b182dc81bb053c06e48459522043465b8b3f105e04342b78d05031217b453e84a5149a4abc3078e4f017e21144508abb158228045618ab9156a05fc1c68fac9143055c59d8b2f1432211c0bf80b12679211645088d2905f2cfc54888d9108a4d9459c93d112a6236c528899915823234561882f046e14741558d0892a7164c2ae868d128309ec28948db92a629a246cca91261a2ce44228b3f021a236479189df017e394c0c388db1582280455c894102fe059c7cd48db967e23647298845167229a446d88b512a7254c59d8aa31679236e59f810d11b2233c7918773093e100c774849f05d2029409780e5230523664688a91196e0432468ca170606466a1ddc2f107752116307810d167e2a442b78e4f16723414422849f23f629a446a8b3b108e28a44d548458ade183c72788d11a0a29a446a88db11b22ccc4d48845145305a4268851d1bb5236665b88d891b72664560905520d1236659789ab07fe28a2468c60f1c9e47ec1738a6911a214c420f8c4691a3394c59888d501d22cec50c8c511579233e1818c7c9143233c46c88a111b623443f3838d016205fc7d6460581d20ffc3024b45846a2702240c52716890b2e1c683ff01d20b2c24051259c9e17b42539124918f231c696513988e6308a698cd31090118163028caca24f12fc27b512585ca492279dc1c90eb9376e04a8dda93173cec8ee48078e86192c9ac429d854e262c14e8806912f211c5978a19029e225a774c3a51ca93b9e2cc8558935b05940b389ac9b0f3ba46c383b1075e3b926c3d125076a3b9a44ac8951b0e0ebc1da8d849dd33ba489c83b3224d462e08081329d4f0fd48c58ea692bb0b94120830112ba4dda8c5c40108e5460e53488471432) (ReplayFast.packedGroup 6 0x292e5258aaa908b21141314a4b94962f8c59a8c14926324c44c0893d111a2cd44b8489f971a0afc1308157030e005407c89df08e222a45dd8ab1113d2eee0ab8eeb219a3d9c818810b2732228a5b2c51d1829207e40f88748c0b18144bc464b85322e9c66087430c962d9441387ff109632b44324b6596ca116c4b38a7f195a2eaa5d3cbbb08b621aa302cbbf15362f545ff89070c0a2dda5c6c2bf171a098256dc4db15b52e3615f928327a20a947b680ff054a055c00a8933120d2da608092ec96a34cac941491994862efc54d8b010bfe2462578c59325052b666118c1d14bb0ce423949b595de20dc4618ad715f24b6479648c591fe20e457888c514ba477c56c4317936a373418b924c962f364c2bd9054955f192485849b5971a26d45a848618fde21cc7698860923339341fd823b03f11c165fc8705177d21fe58d891916d221fc0a78aae90f72c5c48b8aab17c62e9c992887a9197232c420809715bd21763d4810c8eeb30bc94147338e66115c42e89228e671ccc3ba4bc388ca100419c8428973f19244824af595f219245f7485d90ba1d2c556867723862efa46fc3ef11bd1a5e14e869715ea21ba54fcbc310ea2a7c22a8b9e9d0f043423a83709cf745b44204cf9984a285a427ce871e4e02ca40fc81f105608ec427486396ee0cac556485d89d631842688c14909f207c427887910c621742fe84d107f633e25cece9f1f8d2db60ab894f1196284c5688aeb1d1a00fc5ce4af596da055c4838a35007e39ec5ea80e915350a764a788cb14262b445758a6515ea0a7458b516d929e232c568928915bd04a6995856f0252081262bcbf117fe2e5c9678c56a2c711d422e8da0a2bb0c0c4c5515795360bc45214697929e24f44018931111a1a5c4b851478c92232c4208b1115a2480c56f44438886451690284f69f1f08fc06c8af7023633926e3c01319c936566ca8f351b8e030c7c7502b818236ba6f3cde7108d3d1e7508f46a00f191c6b44fd98c02191c556892315c641d4229c45315f53f0e1c2837102192f1626f921c97471d3c2ad4b7da70248fa3cdcb7d178a1e6c5d14fb589a2141a531c64514c53e4e2cc8f518606477279dc49f1ea130c62c78ebf18613ce62c78c319e7613e2444c14f111128d60a789068b23164451a8c309e3b451c4834e8d9082451c4654dcd9b9a46ec1b68e8c9e2f15b478ac33126f9389e07b8c209c2f072c44ac30905ad213642688950186215a5eccf771f86030481d4a9f90ea2e7c5ec8a9f12224c945854be79e3a385c6d14ba99c5240ec0668f76950f225c5d440cf950e3ed2064c64315f5031678a80c5019e032478b40c59e7203147c94ba99eea40e4803867d1c4d2d8e23a845d22a129e66e48ba92051295e62a84ca94072e9c95a8a7893eb27d45f3914506d6452a4fad14d2056453a2d2cef3229e0ed48a44591953a2c0c1788a4486df018c2d2436987f64f620d2c1a50b21073e2aa81ce834b069417b89f514ad0d76a0383791fb238e21abc36906de0d5c8b0835d22b50da68b1916d22ba0d7c8ab435786d20d5c8b849f39c52453c1b0914c8e672d8c9178b9e85eb1ccc50182f305ea27ca917c32506522dea5b1c32706522d8a8c4d1891681451e0a78b00a0570d548a44be786be0d648a34b6d96da238a5d4c35b20552db653a8a1f16da1a5c5684727a0aa20ea2cec59d0e4d2abe5d4887f12322f9c8ef8aae892f4aac24b4b6588b62d92900c00f22870034131513d83f608142b481d0a26f4464871818b215542fe5c7832516dd41f6193832916bd15f62be9142a0c705bc9004fa5880248ba096c12d00553e66080812a9837306c0b785e3276537fe6ff8d749ef341441b0904a9e3b3e640668f1c9a7b34f451549b586da0d84885484d909a26d47bc4f9b8c2213743d04e7f894e12a41a24e17a68e36e26ffccd1031e39fa0cdc19b21410d961b28dfe9bcf21b41f7884a9aef379c6f94b4b9c2e35da15ac645056915f62be8b4a9c2f3f7470b41d99f363e940ec8e6e9c37386c27f8501226d386e86384fd21a537fe899913d1c35379e8638361219536b66ff8dad1bce065483e4dffa17e37fc831531386e2211a8fbcdf906be37f282bc06900e23a72735d0571d82076485946f78bde024412986f69c33079c0e54b4383b235ea44bc8971685345668a8cc096a338341aa8e0e8afb2d442be47a98f5239aa70bc86f08b22efa1b2c3651c320d7470b436586ca47da973c00d001e0992898d1311c3a44fc1b091349a47059c55f4b5b812e1f3e19487cf1a4515f62be8b5aa56b06f44b1524da2624c4a5abc6a703712d2e5a58b56a407025c28b84d114912b962f885f315c941d6565832b15ad3c1e9ed88709ad34ad441b46d78dae3c8a223c405088d172e2e58412957b05349d24a8b8c2635a24c2d2c5278e0192215c42b0c4e098a422c6270c4a4cb23aac0fb237917d62018985248d0a963238afd257e191c41b8647054a4ad42fa4461805629da152d3b70c8e0a942fa846308b6118422785270c02251c55e8ae320ea1d54253849f1596230c577803f071a23a431684c3191a0eac78342a58c8e17d4231884508b623a41528461089e149c30089470c5a244c57184c30eaa2b2c9268aef074e0e349018a8b133e4ce417092e6a673251c52d81cf037a0afc87852e7a49a483e11f80fb2381)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f42f3884509be0994422885b176a429c1738627084e4a0c454862502ae0a7443f8c7d0b1e1d643b988bb05f22d1c24886f315622a246d087ec9313191c3f2487f9e7221fa4c2c01d001e3f0a42dc85b08e121fe474887f228e2a7a4c0c5ef19b124c61328f13176924b6147927709ed24662c78b7d0eb1216e52e83f50c462114835860f04ca17bc11e885b0f11211613285ef0c1e08f42f38845123213bc00783851829246624e8011108a0e1c488c6df15212116132823d08e211cc19b931910890a7648882e704ca246460f8301053a209427b429d84ca08f448c830101760a3c50d860f0bde0a7248cc1d11222099411e82e704c6079c37992829223099411e860f0bde07241708a1b0602307c0e588b789ba4bcc77348b5a14e189442dd3cf2505207e20284bf0f49201e4038523170600fc4c3480796fe00fc4c0479b911a059c488477da5e228e23bacf1d10dd1d2630787488eab05b46e380d888f7312458d8c4908f51c6e100870da5e24b12236c385021a11b41ab45ad900e330222dc23f05c21d521d3c56b279d099613282bf27d109961d38265105e4a0a1d3c265074e116c2518b5088b70e9c13286d708b61c342d6847111520afc1528f6d172e2fc45bb89790656059c894801d211516b61d385ad04c91c361d382650bde128c17487748b5b029456c445b8b5a1c34152859908b5103e5cb8bf117fe2efc431840e8e1b09941d384a3057e216c38685ad25061c2c36b8a128b5b099415f885b074e128c1748f1b0dae16b2386c26505d20e9c25185ef0eea0a92382cb65181d1b762b78984874f4a0c729869704ca0a94941882f0dba0afc42d8f6d030e1c1426183a725322ddc5ea838d148629445fc4705972e2ffc4548bf109a6246440f46dd84ca0afc97145ad88e222a47b68c03057e08b44bc822321fd09961328f232506394c2d64697919e4a0a2e8cb0117fe059c1108a4a8b5b4a0c46789308a13006c994447b8446253a219c43312f1116e9b881ef03063292132c2651ca64a0a219c52f02ce088c525429d989a4772132c265053a0a94521429d853a099421982a508b625442e8445b854a24b454d850905e22c021b4c51d06d110ce14e92832656127c2e8826505490da6269933720c90ad622d87ec84cb0a742198265056a22d41b48c7d05de11ec54d8a430a131a5c11d8923172e16b45bb832b1626134491987430d96297c28e8509240d16b62d686b38a3a2fe22d6c697172e2ddc43188c90d9a2fe411d84d114be16b4284c3fb0db911ee14e82b504ca10cc45a8fd906d305bc33a42b5853a0994219870d0a720ad434b847b17e2290c4a8823b250a2ddc5fc8bbf06560da223dca9b056b10cc56a93e70546298c518829d086609943868539250a2544303877f0e36191446d88c90f362d9c268926884cb10cc14e82e727a21c3429c82b515362fc4132890714861a5c359877d0ea22f545fc8bbf09a205fc69984310a11099654d8b970d6622dc1488a430d2e08ec6018bf90e0a13440b0856108f6099245bc9070efa1b343a88a430d2e14e45ea823b17f22efc0bf84d10a1209c421b8d328efb1a5c5fc84d119be290a15ad3d108662b5414e843327a21c3429c8a6311b60ad49428a310c0e1dfc3228aa10efa337c520477d89a22fda386c16f24b1195e54a8a7f104e05fc9974433853a15a417393a50866174654d8b0117aa241c0748aaa886710cc386445b88b623ca219d2bf054628c43be906704760ee43238afb11862b8c268817f07fe17446998657086609c23bec2a30a66181c3bf877d0da61b2c83388b713122bec57184d125fd26264c4819f01d2240245bcaef033e2f3a386c29d124605bc39846978d2e28cc2fd8a468d2f17f42ff8bc6853b0a7434b88b70e1a0a9497d8a12916f0a7434b870d054a4a0c45b87731426179424f8ee8916f4a0c14e8b34913f059c55f88b6853b1a5c14e81730ae236da14ec17305391c3634b8b2325050a7634b85e524b24a0c2b5829d0e1a3954313889f04a630dc656489f857e099214ec2a515020a72398c34319dd1a5e34b8a6515b64a0c7468731113e2d24628489f94ca2b6c44f82bf0d2e4a0c7468b6d0e632c2c3988ade96db3e445b64e8d854a2d247ec4adb94ca0afc44f928315b60a946568c3706663e442368457054a44cc5488bf9068e2efa656c2a5160130de1528f91054a004c4838c3716ee00fc5218bf902fe06247604c37854a25e25b6c97902ae02f40098b7710de2db44838a35007e3a72532c0a7113d1a5e9418697186e299459a4c37a5062b6c498c2a515022c0234bd283113e183c34b926b04b63f445c6893100263c5a34bc0ff0122004c79c82a50d2d2c4629386070efe1d140b38c9d19822fd24b3c29902ce1ffc22d8966954b40547d180c71bd529965c68b10916f2a9445b8a75186e2992628c2a517c625e2588c2a5155a248c54087318e62253a575cab1120d284e556897912462f8c398ca1316222bac532823b0bfa13443988c9c97c72a6c5f18bfe982b0dc45484aab94862fe46288a9a95030a945554a4b957e2a6a498c2a5113a06244988a1316222eec57549319262241c5258a8117c72fe45518bf095032a944ff8a8117770d1c6f84b8d8ada4f3a59acf39054a18163028bf095572aac48343338ad64bc41994aab95362f545218b3517f1) (ReplayFast.packedGroup 6 0x574207928283df029c0aec265047a0e1412e8265036208f430785ef250605740b083c1088e07bc9e8878907f2109c5f886b305fa21ec660874b155a19dc20888cb0ba20bea213c527200e109a214cfbb08860a3a1e0c265250605740b081b104ba08f430785ef089e07bc9e88789080a10f427c85790782109c5f8887b153616b45ea81bd0852253a213c647118a4a6426989b485f710a44b841ef82e605760d892830986097485386251f06057417d81ef116a1da403280810a310bf62e8888083df06c461881cd078241c40f78881200e17445f841ef83de2fc443d82fd10062104110889e85f706c48538f830c4a4a0c26182fb279e1464936939085f7113c12e815d0362429c7c1928318620bec1e0c5270d662fc217dc1ef17e2315c21941ef92264a64323894709a6059c4da415d8362099494190a71f0603f45da825d0a1e055c0ae8c1108ba109c63e858f19de07bc13e80110782368455882fb0fed109e0d890a71f06130c28c800b24da36b217dcc7d0b1e33bc0f7827d00220f046d08ab1131105760d890a70a1e055c7c180fd0c4a09740ae8527095e005c19d845d15d50576853862503623e0c9418c31075209740e4850f05f6057443782fd90f6055c78e8f41204241345018427012e06f444642fb88da11720aec1b104ca429c7c1850f01fa18945da815d04fa055c8bf842d002e47e20aec1c90362429c28781571f0603f40ae8c8d215a3c3480590fb20a64544558806b0cd905760d8928323ba429c7c18c31075209740e4850f01fa191c983860f04ca06c45da823d051e110c5e484cf23ba15e4854826702ae0a44315806702ba2bec5b1813b0be2181c3c1865f0a0e1414012817d05fa49e417d83d507b645f20aecf41204241347f09037202623ac824815d011a0504292450fa14e189412e847508db0cec2574429927a258c2148802888f3e0c25f8447244247aa199c0110fc90976199825c8787003c42e433384ca0a7611e86ac84bb06c42008265047a183c2f7825d053a05cc3c48c6b18610a761328401047a2ed4853862717ba24b413e844d0c6a1e1a12ec1b104ba05cc007801d17d2119442e425d845a06c420090a70c4e0fd40088484836317bc132829d036208f450d830105c2307c05d80a7051609645d9825d03960ccc00d800d06af11c4236425d8c1e22da0d8c29d00320994941823d036206142ae827b04ba0a363128d0483630d5c1329283047a06c428784dd01f229b414e8265047a02ec14682570bde143c69683c312be181425087488c0b13749c2842b8c4634121e1c4710456003451842b5a58a1bca0d8c29d06ae0994941823d0c1e17bc15a856d078630445c68bc50036004c0d843c3915211c414e800d0dbe44ac2938b40856b0d5c1e1829d003611c400682b487874a0c2b583c3053910a6992888c884f29d41c68a8e881f15ac1e1c01b095d0d5e053829c866715cc26c906c856b0e241ab429d84ca0a7415a82e117650ad6132823d0c1e1f8c15a833305ce098c0078157250602ec9358951115203f46d087ef0aea07cc029893e8667109c9418179056a4a0c2b6833325e22a243b44333884e17849418333078602ec14e8e5d0fc622a40ab8da1276e21045f1880287870ccc21382b50fc6055c2018f33104203f40088b4b07b2414c7c4900b1c92041406687ec8667099421385e1053a4a0c72e82b50fc6055c11e85ef0666473422e8845030a003c55982550e92128407e80bb22c6103c1e18ab10dbe1f9a207d16326250ad615a928302f2109a15ac265047a0ad41c2c2e702da098a15ac7e3084e178414e885b056a4a0c72e8fd9081e058400e83850e65103e42d82b51152109c2f0829d0fc64a0c72e8fd902ae103c1ec8705191a39ec2148875100620ac5518878885328d45cb8f412026025c3cd440f91523f6420742b590b609943f184270bc20a7411e84032506397415a8161002a0614559829108521814293864a885303fc0ab8ab10852241a15ac4270bc20a749418e5d080603fc42d826502ae1f8c11e842b002e21fc302896719a20ad243fc7e304ca08f42158017176a0a4442d84270bc20a749418e5d080603fc0ab8ab110fe149c483487fa15a10a43cd4385801e0e1242dc173108b4a0c21385e11f2d1fbe55887ec86af0d141ab810c8fc7109c2f088450fc605b42138471080611cc2f08265047a216c43f87ef089e061455982910852181243fc29d084e178472e928290b74d3c941484595e214323f7cba125051f96313862500160f3a3f1d0a705ce109c238928308321f8c1c184728fc74ae49c8443392b22dfc5c08ad1154629d2214c88b0c8e244c5728b10884f211442d898504ca08f42f784270c1e179c26e885b08521cec422829d214e0b9c3f1872d115208b4518800b1d7221fc2938987130610cc4be47e384ca08f430789811261109e42d8429108a109c635800f003a11b2213c42910b62114853862705ce109c0c288a90fc64ae43b48a128fc7211421490a705ce216c3138427030a22a45098b8d02ae28c411580f9017602046d08ab10fe61f7c3f787e50fe22a8c3f14a31915236b2509c539045a21fe856911b0316439a214c87f10b6284c21488a902ae02ec0078da12779284e43f90a70c4a41aa45dc22b127d21fe42d8845130a21fa214c01d085121fe2f7860f04ca)) (q (ReplayFast.packedGroup 6 0x24c41b08dba90932b1c46e8849140226c23c0c0a30f01253e86383e1219d24f69b2815c926f0cdc2e884f0926b213c6dd835512633a5c7ef8e97191e3caa495c17125d1237e46a88df120924962b98171169d23ae49b8fcc91970c0431647418bd21d022b3c56700b5231e7908019182523166888546916f47f400e89f0916b07245d1435d86ba476a456c3430ba1227e0a788f2911b32848804881a57606c4420487f8da215e4680873e901337ac64990808557202415582a7106920264ce82b1101121ee31587d490f34114581487580a6022242dc64915ad21463218bc08be3059c2f8484582d2059c48f484190820ac4153880a90833ca44cf4779847a1de2415c0b31d42076c7ad47fb82ce05a43fd482181d246b2401c4a7014647bc88047f78c92267a124c249082509763d8825c8fdf04343ea47e5a312300a3f1c49f08061dcc77447b184820c0451643c5894a0f123c0c33f261d1d662ba84c312d51d0630791a08a9301542a44705860249c234cc8e9054a18045c6862c8acf006c4f6429f8ace12a430882e50bae0a7a15ac40309824c1214fc39f16a9099614f863f056a18041328a14853f0a7c15ac601056a099431646599d92140c77f42b5856a23a21cec1bb27910ad632c82a50d324a2c38281c70eb20e7415a4705854a233c94546998cb20a9494585671a0a222c30092810c8e05ac5048b4515f507de1cf87810e8217840fb46598c0206c4323829f054a0a8c0b0860124fa4a2c5049283046a27044c68afa854707b4151891288c7053417642b38026265a151c63f054618041598c2888270cac20942a3a63a18040d882a30a4e1804231824125160c0432c8647251e47741f5870525024a0c950855d0d3213141ba80fb0f611a662f6849f08062aec25f8a7d270a251c072803f19a605ac3bf89570e621a6422789e702211c1615183010c0231f4941465988c60a8c94583010a4e07b43008647251e12b4474855d18fa2ab494c8fd90cb212fc57744638c8e49f4231852713c23f1452d44638c8e18042318645250205a49458a5b046e49744e086bf0da21c1462f8b0e8e0b44bc57d44638a4e18042318a5b250205a492e87a70d8a0c8c32784e70b8a3aac22783c90e0a18b2231c5270c024a040b4846320ea1e9a231ca550656264c49a846311590a8e30087e3053e0a8c132927e8fc714cc300879b048605a415d908c8f371804945878782ba4a023c2c235240d0aa604c82a88f07147470945f5893e17d23b7c295236d0a4e14991b685bb0b740ae475d85ce460a139c5e104e51b8603c86e08e67129456e46ff8ac6231a24cc2d10dfd07de4aa849903ed197e08188508be305a44924463813647d2221c169138110b683e90be83db07b44f888e8877b0b945d941ed8c0a1804941846303da4a2c175857325e21b720f6c60125064a2c0f6846305f6149c92c83bd089e15ac9788065233a309a1dec02b088507b647483bd03da4a2c307846305f6180421682eb1c9e061423a82c10cbe3844005845d213910b62b584630be21ccc2e8842c8e670d0c2f8c3bd08c600ac17d85270c021174221c6010c8e4a044458afb14b605942f88eaa877b118c94581ed19de23a426d85650c1e110c2c78c7d069213e418083bd24de0722398cb1f0c0d1c1e1208d368d6701bc4f5446388c6181617d906888c723a435984630c0a3c847ee46b38c024a0c3838463251618140f682fb0a4e180479086b308e6100c24f89a88e0f1cc430247059e724a0a231c60125061c1430286011e424edc2318a908e0b180494181ed0c0a4a2c39882fb0a4e19b4359d31d0c02191c9db929925024a8457d8aef012a17c426a838d0f0a181c52d877f06021d7c623466d9e7612fc494465f8602474a325c5851b25181617d860118520bec29390070c024a049508507155914562f38515069117462f085a781464402219c403093e10ca2a4c4a70146462a292d2dd0515143e00880888a0f026c65492290c0d125e2b9919e88db026c2a4938c888f021410244438b1e4dc2219c0f9092d06960d282cb068e24aa215c6270409109e84190c3031643f21e0c5a7258a17021c2c0fb1aa50d5e17485e325ad0ace300815d056643b217dc601036107be7aa8d99031e3d2a0f6d259054906c6316815d84ca05740f681b1138a0c048f0802a836306c40f6912f250506c60f6826502ba07bc94181b105d2128c2c98ab923ae17020d8c2e9036107be0ae80a103da4a0c0ae82e9214e10ac12f41ed84ca0574174823d03de0bec1ab830117660614144802b04b207b40f385c304b90d5e1ab80a102b90d5e0f7816d02ba0d5c25384a3070a09940f782fb05d208f428483c126323a1a1e0c00b0e0645d21abc38504ca05740f782fb05d208f430785ef04be277c3c48509249210141ab438584ca057411e92a885fb1ea41c1810c85f707bc132815d05fa286c00e81731f4a003c17d42fd83de0574941882f0e16163c25184f90de631b43ae425f82021c1a12ec3011315096e261806483df05741748265036308f496b415d84ca06c40ae82e10602307c27b84bf01f5057612d801902ba09940f792830aba09ec146876e84b709940ae81ef2506157413d823d051a097a0f7c15d1cf24a0a0aec18504ca08f40ae81ef04b6096496541ef82ba07bc12e800d00360bee1c18e8684bb) (ReplayFast.packedGroup 6 0x1bac84a8eb52122424c7a583b503fe24e490846eb89c602ec3f743c38aa60adc09f872723aa004463d84fb0bd2002c0a588b908d211ac47f86eb03220f0c00680bb129649544a28135165209dc31184a30b76101c62646eba12a3ad484886eb21250f0e0d191030346441c76d83c3220922e609f801118f627d459c455381720034411872700221fbc271813f18f623fc15c82e90aa51fbe7de80c11edd1c9e09f84fb00163bcc84c87272212076c8a6800b1de600448a788b922911c9e0a5800d010a2f647bb803301a2454423480ba827f002c39387ef001e0034174814b0256036409f48f9801e26123f7c0110e4e23e464989f512b218949c88f370fdd25664fa800d12d2188c79b85c30fdd23e68ea80110e4e002c0a584691296226447c86232681252e1758625001e0034257894a91f323e48ea846902ea00344a5c0bb12e6208a47cc00f11f125260ff832f0a2e0d8a47cc8f9057125167aa80c11f5523e639382eb001623e400688d110c225a247cc72705d64754005814b08d222642518185001a2a340954899801a04d244bc899134205944a448618c4e188c594820490473d2c0608f9e8e4f1c9c8ea47f1a2a203447bb47278e4e0ae43a3800b0296004400687f11eee3bcc8a785a517b200d4908827f0cca4364012817d0fe70c3c93b91528fe3148c28e870b11fe003c328472782960adc00880b90e4e00345ec47e783124362393c7470e4e148c28e870b11fe1f8e98c86508e8f415457d472792ce23fc28e853520aa2b02385d08715fd1bc681181972039186e9de828d81b2154c173828d0c3618948cf82e900163e4c0e680f90de22bd40ab897702ce334448246f1845a1bc432489468de307542978af48c37154c173822d02ba0ba406c91d502ae33e45f38d95035e068c6e18da7018236422a9d1bf04c5127615b8bb488fb007400b899688a3091c940412d825a10ce007801d0705105e48a883887334b7c733412d825a072401593d10c5904b609681c9199600aa096c175002a0064007801d05d214c409681cb0392105c043812b05a631f43d48398882f08fc38582e901121bcc08c8c20825b35ac09681c887e706f46cb8baf26b10b2623e82c887c30f4c1d786f0878707fc37a86670f1a059c375436386aa0fca165c681242a10dc1f08d63028d07d63218ae2835721c4052c643106d000e05281ab0c2a183c2ed8305000627dc28641ab83ea0afc16580a513020d8c00e91010bc206aa1b1d1bf102d0d761948e3284bf097c84c9109034238a212fc25f1c1606a483b42cb8596007415f80a5059606ac26c800f10ba07d415f80a5059606ac26c8981183a055c26e800f06ba1ea405d8183002a144c3f392eb04610d7600780a50306144c2ca87a90306055c128800f04aa114405d8e17002a4b143f341aba32e06aa165c1f5014a26041ae93f905950d7606c80a5006600446498063237e30740c184c5142e098c28993910e8d0b2e4c081f5014a46fc13182cb05ce08b40c184848597098c31282cb1a0a03641ae42cb81b20434165830502ae060c4c1836327290c363f8894515d1097e0d181af1bbd07d64b580a708dd069626e8576814b02942ef861b240218543078305044e069418640a583ea029412a825907862604253801d183a3a6412f43c3814a094412a82bf03ea1274219896b1302277c20b801d0785105e2f7841723f630bc0e5845a882f188c20b85bb0b8606ac44a8553211e35aa219c0a504b21274219801d001e11bc60e87a908a3055c08682cb112e0c14263884701723f047ba80c1207110ce052801d014a0964007849d048610cc61180ff06e204341658305104510ce0528259001e1274228837102ae04341658305206e38947b980cd108d02964c0843305d2261492880a5094e205c93080170e4d1f861bc835f1c411c9e09a8859090910ce4c08989086600340058033002203640418c1d060603f44fa937712b110ce4b58157130226240fa849d0bde25c406c87a90646107420c91fb030e10cc2b692fb0b8616ec2f38579039249b405f8b2d0716154407c8955129621843f98727185910ce3d480d902ae005c05e835d27a21f8c07e81d112aa252c3f0435d8f52005c219815701fe131c4aa88f906b925c600d87a891a315bc005803304520812411c157098e2a1a0fac8d1003a25c424e88d11cfe0044174801b04c649844c98823090a07d44dac8590269264e17480110036098c930822d09092616174800d001600cc4b480d90106128c7cc497191a2007424e8989130a2344008801b12e2061c228846f225525c64c2815712e20b9c13192fb24c202f45f38de71c8e42ac0c790e2931312744c3c10d073123464b588d108dd261629d85290a6a30224c1ca7b2075234624e88d1001e21743ea4959926a1ac2468c959183a036446887d492b312743ea87eb801a2172223c00b088e00ca3f0c7eb0fc1127624e895912d51f9e69e89630fcd2606237896a893b26040b9849c9303096400684af0ca215cc4b8c22d030e12124b5d1d5057d25a6005934b00651fc611289688fd71fc45dd87ea92cf003400780110939258e6ca8be714561f040d78197018236a24afc847109b21345904959868611ba4abcf3f1ba2030c7ca472782ae29ec29487269297055c0168be723ee29ec294819120aa252c6ec49559aea))) (q (q (ReplayFast.packedGroup 6 0x75c1d683b1040d075e4c290cb00ce010c1f883d3130104ee8638045219a260c041901b00fa3b0486583b51d161c4c377840d008f00347a940458002432c03390c7004e0f540238ec1008a021404190b720360e5486283b50276430c86885b506c61c4c38892351552199c65f81ff03ae10bc70d8477099904ee041901b010a42dc01a89852196019c105813b061e1c5a1cac011008908362178cbe808b018c00090c7008e083480d92cd00890e4e3e48df2841b3b046f990cb07aa2614033814b041a25ac350871307e238fc1d683b1043b3fbc103d39f2191075e03380431b1a2602022c0451be503b621784410d0e3ea2023c07d1be60204022d0b7035e4342000d0cb219e261486380011d82011c80d8083010e42dc02290c9131208743594045810637cc04390b7008a432c1eb898500ce03b41f887110cce16dc0e981d712f903b6043808321960ed4862801d0f55011e01a802721960f5c4c28067027a011c3709239041a37cc042830f216d011e02290cb07ae0e546f98085216e082c10390c3216626843888aa90cce011c8648321076203b41c98fef08ee0b4c080404780ce15541f181cb186a074c16989b1008d0f8e1d68a0c872b04f486583d7130a019c031820d0e261ce41f883f7075a0ec486483a308ee33a2106c0290296261486592350d7a398c6bf80cd1ea602ec2178cbf0287006c8624045804e432c1eb898500ce434c02290b7010e406c0a190c906420ec41f8888f0e261c441068aa90729050e8698045216e02146f980872036009c4c290cb02860f8c37687130e1e1af410687371cc6162425d92c11afd0f8e02290b7010e406c09e90cb07ae261403380630b02160c10687130e720fc425c83ad243108364c2923507c6320c21781ad81763ea20a1d01b21a600d486589850dc201ee2d590d0808b00d401390cb07ae2614033821b041a16cc03d86e10e221c3c80d86670a56050c04187ab21863fbc02283b5003a4312000d0c7004e433c4c290cb010201fc85b901b0002432401d81ad21a608342d986e0835b4324190807f2036020485b807d1be6009c86590cf130a15e40d6834b802e43120d6c3e1075e1c4c388888f035a06843778aa9040e0cbc2d68c62861f16d48684001810242dc86583d7130a264c03f901b00fa37cc01390cb07ae261403387130e1e48d4402830f1a8e00046bf92c10695201604090b700c6083410390d3216615541d28081216e081c859820d21a6014c40249b1820e3fba4d0c9852196264e61f90d0931337cc01090b7006a432c1eb898500ce0ec435983f103a6075c38790b3028614ac0e48fef05a6430a4c0c981219126168658d77218e0d544c1c011218926060818107244a3fba4bec805216525ae93b8d7e808b011402181d7020631c4859496988823ea24b3c0b91afd16f61ab8f968b3305742cc8d8323ba16f418149598bd233ea3bcc2e9056e1de400c91ea9297270c64e429f853e00aa3f8ca830fe212124a4cf4f1b46063c7ac49458e1621b2168c5e318fa0b4472e493980161212355c4eb0b9719dc2e5431f863e0ecc07686ab008520ae0ab802b0605161e4158f4687870f0c2c3836706be37422c3d04706f2373a1cac587072923b623b84c691bb041c777482982ea33c4411c82313c605a4493482393c625f20e2d2170389201e2538d4e8fe70ffc25887768fe34b542d047ef8d1a0572393c1bd1a72497a0e0c22103811c1e3bf816119911bae0c287068b4b4d942d241c182ca0702337c30123b916f615b82e718ce00646b945a580061a322a9d15716010f468578de9035e41fa074cac7166e2d744d888dd14d603a447643c39ef2375218cc5e306310b7e1768ae105bd082663685bc82b7056c1048e3b032e37e2104c1af032a437a0add1151c1e067485d413fa32604fc0d7819d217104fe70581971be9031617391d6812706146268277237d01ae013803b07b648e2012c00d002203148a4800b1de600d404983c300d6052c3f88bd91eee09fc085914f21b21cf401282090fe61992062c093078601ac0d18197018a003c82c827f1045031604981970346004403b806b027e002c06285b510523ad48489059076a424c1b181850e2613ec1e840c5801e4252049c00f018a004403583c30016024c84c90951d6a424c848800d076a208c7a5921104fe19a482c92350a0207fa062c0110016324c00691071db6440c7af83b5018248447d98669017648d42178cbf2209024e03583c30126453c0068f7101823efc13f819121ad024e1a9801100d60f0c005807901260034035813f0582149c00893a905d20ccc06285528127052c8a4914d1de6169418e800d006a3ddc5ec810b242209fc31b866521b2024c0ad40c5827e19bc06283b518f619446ae880711c519be1e1806b0fde09fc0c890d48aa70f0c035800b01660304739819104fe3b0a1e1c06b027e0afa062c4e3076a2dea035c8810016052c771806b0022448488e83b5001a03147b292110cd219bc91a86ef0c72154c019800f010a49d41e1455386a6448c88f831d12910f0e05d842f1902447a09fc68d001e002c39391d50022154c1e1813f1926003437590951d6a41dc8488823006a16d41b5827f24ee416484b802504121b82375c4e30346440a09fc3c3027e1c9c8ea801109f6002c234800d0dd522e62e087d48dd7) (ReplayFast.packedGroup 6 0x214c0ab8dd3029e407a07ac15f170e2e4c1d681d30d1a0a4442980f517221f6c26a93cd137215e40828a23031202fc0588dd31f5a2b5c1108fa724da3ebc1d88e6e820b214c5c981d326ca2b5c4de816521d6118447380a902ae00fc04a93fd002a02ca07ac33b23f903be682818881db02c404fc0bf1f6101ee03d8645013d02d640081651019027e03d88db058230a404f85f102ea423204fc67900f708b423d8175104630a476f407998522c045ff8979153607044ed402f805e01be19d838280bf017c0af862c80bf017c4f8802f02be0574022c185008901a60ae82b880bf057c9414047830a1212022c2c1031900be008802f001e057c2578625001a4ea2020c307051d00be007802f002231ec0c2402f805e003c0088d5d045a064a017c00f06761942010cbf9149e0082014d0e3230e140c8b84027a1ca14048b94021974a448a004c6f120750006000814a800b0fac6a440018002432401090cb01ea3b040028df301e20d2a002c0f5008d00060008ec1005e058a000d0cb005e406c00290c5000200a47a98041001210bc22090c71f520f541aa87530df21f1a004d0c70012002c6f94009a1960f5400290c5063a009c0228041095a00bc80d807900523d4c1c580210dce22c432d921500e632fc2fd8d671fde00dc0468137020a19f407781c30012463c1ff823709ae4742020c02f2036432c03c8005218a0084867813d00be054c0058df306da010466a405fa18e001486286a1246a433c0928cbe808b001410890c4805f432c863805f035a017c0228021000a43140178df30dce196c3408142808b00a40228f5280bf0014862802100be196c373802f1be5017e217800502764312017c02f008f002c760402f808e01bc6f980691be610bc00290c5000200a47a98021218e343c017865b242a1a043a9805f129e02d44b4406f80523d4c04f8005218a00a47a9802101763ea40458d67219e431c4a78147086e1a2437e875306b24342002c0291ea6008400b8ec101da431c865800500de04247f780111be635dc017865b01763ea41658d67219d011604581ac800301ec760800b0002433c1c5804521950006000834c80eb0bac6d940459be601d4022407b80f6058e80d80f580523d4c085800480f700a47a9807b013f3fbc084800480f70e2c023807b219e00140819224808f011c002407b9be601a4022d0cd219237cc01090cb07ae354402290c907d201ea022d0cd219637cc1bb83d7004200bc331863907e20eb41d184771be643348658377004200bc32d873707ae354486384310c8212d2002c0051be635dc0a580452195001600890cb218a084486590c50e7a19a433f9235004200a47a980050816027c04e90c70e7a19a437792350cca0ed401a802702a20c7465f81ff065e00242fd81630a2e08e4620409f80523d4c0458fa90176083486340058e7a19a433f806f01ea001404f415187aa0ed41aa80da81db432c07681510002352c86383d5085e0084037802f0cb648541a78e1b21a1050e0008147028505460088d7682870d348674125885e10dc0d640f18dce4a4c1f0407b80f6434a022c0690042398c0228661219e18240a8404580f20084731865d0cc2199c304804308f238fc1d6821c805300a40a1404180f200846a3402980820114191820b00520e22022d0cb024a010400d90c5203601e4105835300421b9c331863901e2011414090ce808b081c02290f6824b432c0a1804102ae008408181250425082e346820a84271d94760420b8416081c23a420ba19a081c8d7845c840f43441038021235e149c4374207a196102421090c504160eb402082110042081c373421186aa431a105d0cb0042212c21090c501e30ed40784207a18e19742e9832c83af11d42538ea6804300840a5d01b0002056206dc06f1866010a023c103236100860108df301b63ea4060804681eb0ed431b40dba1a200846f980f501b6432a07ac0211be64334068804681b701e405d842f002249dc86390c5219e253c1ac8cbf246a1c4c61f86ed07e242dc2d583af21a62a9c8644041801a37ca010c0210052052c06d90cd12d603347a98d7f008203c60098ec080833fbc4a790c7020e03c2010c0290296036c866896b129e0104867813d019a3d4c6bf80710042000405d8dc5085e004c760803501ea040c07d8c7108ee0194859938f096e084c30590d30e2a0fa48658d7721920ec41f840f5a18e03c605d842f0036082c86287530dea199c39e90ca808300a40a580db219a25ac867813d019a3d4c6bf80710042075c760820704ce0a0c12090c30036431410590c7129e03c47f7810101f202ec69d8103085e010400c90cb1cd63202078d0cf027a01c4083831f2192039486190cf004203d402090b3042203c2020c035039230d40e990d300820864920420b80363432103c0290296259a07ac1431fde430c01a90cf0042000418f875321921bd491a8667188a48e402090b3041608640e990b721a64de411740f1858a00dc07a82c5006e03c417f86950965075e06680131ea504ee90a8cbf218d03b60088df2808b03b48634001a19600041ea90c6800300047608045219a04ec6f9807f2036036c8658081216e0c3c6a8400180c6000480d92cd216e04ec1c94001827637cc02290cd000226148658cdb01b6197433086630cce182431c8e3f1fde)) (q (ReplayFast.packedGroup 6 0x18b4162846508d62efc058856d094a113c2f687491a0a2fe458080dd120e07c415789790dc62fc214bc2cb08ee0b14232846b177e2ffc1ff829317e20bfc521831d13b60a5c31686ff17f2134494e86bf19ae4cc448391c512f10c7623581b085ff11ac17f830f8362276a17fc46b05262fc423284770c5a1bfc73e8bf9160223c454d42cb858a1194235844f16ee2efc1c683ff05a20b2c52181b113b618b406985790b262d842a28bf9095a19c42fd928f0b160b7e11b8a9a81a7477427c82ef060212b454d918f046e034c39a89070d46471496189788597194c603815d0596276a168c46b099e134c9a78bf0859708d414b85ff07fe0e3436d87770ee215e425686cd196a1562162d3b708d621ba157c56b126d0a7e02188bc8527136c9a7428985821c12141d28f0602090493b828e850347941808241085234da136c1571bda412a057c7830c7a02ba11cc23907ba0f948b54239a2d20f7c8bc422f9b9e08460608db0841706740d4818520bd082648b88fd071a238a103d00511ba40ca0ffc1911af507de75d8ec9031e36220f5c2410709077e26a88c50a0907162b1820926e103ae009801501b1010e0ef856d0942184c105804302ea1a7c07580e703d503ae25080430ada03ac00a83ca81d71284309804303be15b4105829f02ea33d434f839b193e27ec0ba8ae103960b7c07586350b7503ae96d92f880874ba430984a10ada082c10381c503ee039c64f89fb0422010c0c18241030a31342dd40438ada1284309820b03be25cc021408d902625fc0b289e4808707fc250856d040e07140fb86130416039c64f82c308ee0eb4348801b002236d48da8cd100ce03ac046804301e73d140ce8d90811b3f940ce8dbc8087023407986950cd6010c10ecead033a35e2075cf4f202a3fac75d8e5f01d648420ffc1f70ada12843098207038a082c0738c9f042218a41cd81ff00c902d63fd80b4842702ec93b87ae838b15b4250839f19d61d8c1f685e10e9e125402681c4842318842ec91bc841b0b04144420b8bde39d2103c1df03ee0e7c0e541ff81024e420fbc4a103d715b44e341df8ada128430982e303ee18a40f481df03fe08120efc1df0ada128417186130c5207dc10381eb242d081e0f482e30ada08040ffc053236616fa0efc2e30ada1284309839b0c5207a4032805303bd07de0fb84a10c260b8c2b685d7092907de0fb895101cd077e171856d040a007434841c3a34e0cf42e841b380c648ec8da8230835b002c44c419f93e61f848a583671c4505de18082411375058e42c8c2682a7057c8ea844f13a6267c09289c90656344c38f8e0502a6193c4eb92331d1e2754897897282a7381432493d113b1051e96f80648287178427783f4827b38c43ea4125955a041409e8ad70b8e050c5c88137171e04944ad8aad15ae15cc3ed80f513723cdc2cb814682872b5c092895b026e2e3c2b9864902862e520a3d2c502a504de09b816909c22c9c29a8ad70c922e543ed812512b62ab48ea846f164e1d642618345085a4b140b190a0820b04944ad885b172a15bc0a18177171e2b5c511812512b62e440a386cd0d820a4c0824147972205dc5c7885b172a2b5c511812512b6067c082c9bd028e04120cfc12512b62e440cf8a770a3a0a6c11a816926a606cc62c8b9305de2e641688a2c82ef06b40a3885b02ee2e520d9cb911ba609b20d6c85b172a04944ad856f14462b5c14d919f1ba6062400082b9024a256c3288ad720c6214c00888e702ae053c53d901e82ef2b5c092895b0ade341468c416395ae058c092895b0b8e15bc0a14163826e003c56b8b9102a7214c593802d0a5204944ad8e15044a2e540a5c56f0b8504de556885b026d051e56b8a230536061c6e98001024a256c0b682b8828734143ed4137828e2e52092cad7026e288c0a18a770476052c5c78649172a34649e88b9309a604941dd414b9a32171c09b8a23028629dc11d93d1263626e45c98b910af213541dd4143955a19245ca81371446074c11081430ad6052c68c93d11a0a06240158dd32182239c8eb901f029e214a0a5c649172a050c2b58d1901ea341459385291721050e3248b95171e050c29a8b27028f03d43ed4143971e059c3248b95044204dc51181d302862e440a3874d19861f6c9e88b92828f059c3248b95044204dc511829b03a61a94349869b0d3a06cc0ef92c902ee06ec4de9227055e00ac42982ef23ce239a0a1c38f137d04de2e381371726190c9e88b98826f2ab409b8881038204f69b289bc826f171c2a081d308c229dc55682210fb6239c429814f02ae03d416e830123ba2c9c4de80a9260e00b404a8f1f010a363a07ac15f27a21a345c38b93052203d45c88593225e1574a01895b05f22b5c09b8a2326ca0c044de81c114ed04de56b8b5f12b6214c5c980b1026e11844738157029e00fc2e0805d1cd904de7268c99232103d69e88137171e15ac9788cab16be03d44ad813ba58a309a09bc4fb10a6057c5c38ad7026e4d9451180bf031214746e9932e826f26f409b88f114ed04de27d815f0eda4c32082c4d10a3a041453b82e715ae1f6c5568d7314460a6c17880d7024b15e47a841058a3a17bc56b84fb020a3e3c5c987db02ba1d0416e818916be288c6e98649172a39445c592af071a4382082c51d09f61f6c47382e715ae05746b981891446) (q (ReplayFast.packedGroup 6 0x49f44ed8921007a256417f403d93ae248401e82ff813e05ee551899e807b267c01e898f0ed2086c270892112e605ec64e403da4fa276c10c89d709aa17a44908301251e267c8ee93430a3a23d40c0803d0a3108663468e430c2612849ad91d50666202c22793d113ae15b468289d5139242d44d591f3195603d44e983fb070614746484181860209046a18825183d050626d8565238e0e8c03188b4821315bc3be406d82d6134c11b81bd24ba281c30186c50d7e060433886d10b5e365c2a3854b0e7e01b408483b304320f7c0a0924285ab06f4440925f0e4e21fc35f42cb904a0b52162ccbb277e4b0a146cbe704fa2ea20ebc1d702ad09267db8e1501863d8a0b1c00b00220f3a082c22302ca29bc653409f94b6357c1978105051a058c4ca826102be0d2c9fc91f314fe2a5c5498827024a027c0b4809907f60924538410584c22a54197815f051a058c4ca832f020a209a146ca5b1ada058c4ca8261051a191c54d815f14fe0c3c41382df02d22a4a146c26123e60cb20b1ca5b04c2220416289f902c62a4c3238a9b1ada057c04f8a7f14e217fc1468a9523aa0d2c8f9844f152e209c0928d1306ee134c058832b07f61c7c38c864f0d961c94275843b032212b41358d2d0b210a366b6809f14e209840af8a7f09f6134428e828d024a380c22a882682c70cbc17f82cb1276088416289f904c24fe40af8a9514fe148c0bf8a990312209c058856b02be31e405f816325e23e9c7c6830315120c5492242ff858a27e413086470c9231e454d8a992636057c0c480bf0cad0b2e2b9816f05ce306c92c82b2858b4d94196426191020cbc18e82611ada0b1454a89f105964b92162ca690a5213ec6b682c5104e09842b5831d14d200b417f8f37059637aa162cd6d02c20d5c4ca82c506c609842b582eb0cea12bc00b8e1086af0b140b0826106ae3e5c6b642c582c2296c13082c50ad6357a162c8b3058a296c18e812514d20e141918827012e00b47b492d0858b0c7409282c514d10e16257826086c7059449d431d865e35b41308cb7061e4fe4146426184c20cba138c169044a06e465e86a684c329a45498261132a09c452d831d18f222044138535005a0af449d85751a0a357a18eca69152609844ca82711102296c54a84d10a3605a46328a9d104e00b415e893b0e8222cc7b4809518ba0ca475181250d1632dc071845914fd0af60b4822119a62d5a138cc7920ce2a6c5348a9314e20c9c13089950c1e09c452d88810a6a05a4276874d0d261a741278827005a02640dc8125044a0884253831d15310abe04c8a4884e309844598a69152629c41938995110214d40b484ed0e9a1a741278095104d09865348a930a6a296c41382b1005a0cbc13089f9072a0494194845f1ada027c53888c9070a1a9c54b83630ac62a540bf80af135e06da130c88114b629a415b8261189e209c0ab8f69005a3724007827084c30adc5348a930a6a2204092832904c244b2138c00d0939098615b823d00360074130410593f20a540bf85fd09f6349453f80b104e21b347548105051b2a544fc91f3196e29a453f8347031237c204fc56d14b6027c6828fda813f27e434c8a9b051a29a40af8a7f104e02c454a818902fe147404f428d8726265434c8a9b06a6296c15e893b02ce0abc2d28cb705190af629a838f152e0e4c4ca8951150a0af409283fd058a264215ec2e7057a296a1caccb70b490e4e4fc86991536349414a839514d214d41c9439582be47cc53f8125122a209a1c9c9f927862a5c1c7d3d118f10e163a886cd024a27e41bb8a950bfa05fc7da857914b627e454a817f0a820a9454d829b0c862a748ee839705de2a1413593eb104e02c453f43778a820a9454d84d3024a4754227828d1c0629a40af8a7e86c7296c6af834b8306489a197ca5b065b191c54d431d9c6224ea146c4e106a60c748ea81250652209c146802d0a6a37ac00890a0851b0494194844f1102209c14689951a4a4c2a146c1250652113c413802d0a6a059c49d832d051a166404887cf152d0cb62c8830522920044714431d94d22a4c0928329104e003c0168535003a38ca187c8b726ca265452d882714fe15ac17f91f305be059449d85bb0b8608a49838c7885ff2a544138a7f0ad629a479b90b485bf0aa409242cb824a05840af91d50d1a29a42278827001e220416f82b7132a02644fe832323fa0b2a16fc15f14d2209c016800f13f24fe454a818723510b2e413802d152a14a416582b713f20b460c391c88597209c0928995013200646d142bd857a473a162c45f104d0af63078fda855f27e454a84d10a520abc3a290f9097a327466084e914e224ec54b83290d320b9c308810519c22a6a157c29b0a5205fc35381b5005a209a14bc403093e126c1df85f4834f3dfc0d38f1883e3192441840e78cb23c3a06ec2c11b15034e23580d317aa11ac31680dd01ce11ac0ae928103e205847908c3883e311ac0ae82c108d60b1478e81571102277c80840e788d6057406e8465055e3a648e280e703e2072416080bb00f239744c6901683e311ac0ae82bd110205d418185532105039e06e91c5055e11ac0ae882281bb11ac94140d388d64a0c235830f08ca11ac14b8bbf07fe269c1c5847701ba290c17f8bff05a2039c95680d281cf090c5df838b08ee301c26385f70fe6039c16f40dd88d6) (ReplayFast.packedGroup 6 0xb3c3f780eb0c4a4bc4544836923aa0adc1708cf927a2073412b818901de055c10c80f91bfe07643f6412982ba47543f782b701d64f44313862507a604a4001810d1c86130c1d5939119261ea44e3834481d705743f782b7031206f4075820a86d3002c00b83828417002c1678e090432082c24241bd82ba1fbc15b818923aa0f4c0778157059e4f4409482190bde183c1b4862926b606f4001810d1c860d1490781cd041603f41eb893503160f341e281d487af08640068484837b183c1b485ef0c5208640de823f01b214240068382837b05743f782b7031203bc0ab82cf27a204a410c81cd0416062c1e681d5037a1d1a1e6c3cd0ffd062e1eb818b2032068c80f418b8322062c81243d7a01e40340cb901486d3188c167815d27a203bc10c87ef03960f5c1ef82b702be02fc978818902ae04a41f080f90b862a2490f8dff078a0da21f0d3d1059e072c1ee83d687bf086406c83dd801a2ad21ebc0ef02ba1fbc15b800307ae207c22d43d7825204340ae87ef056e188c8ea80ef02ae33e450b8aed0b86324c3d483c3003623fc4aa853506d10f4e15b91f308ce000a167c15d0fde0adc1678597147106f628e88fe8253309c09489b90b2e4b12094c15d0fde475410c856b095e004415b89f103123e5c26780ef02ae19d40e58c27043626e49838579010204a467c840f243e364c0ec809f0ffe06f42a387670d36365c6678191031e381a0ecd21f0e8e2f9c0ec81910a0206746f141d983b20f36444894683b307640638def1686375a094c01b01b103be10c85bd025203bc17482190c46158c01583cd2286002c17487ef04a61c0c09a43cd8432082c242815d0fde0adc7298188841705743f782b70b723d42094c1290b860ba410c80d902ba4e0c077810110b249b4095412985d205743f782b7270603bc00d93d1001a00ac181820b26ed03be10c80ef02520e5e114856f260e16ea105c15f10b903be0ae821905d215bc2de860f0fde0adc0778d05270620bc9e280d9119e3d4448d8579132e02e40ac800b079a0d4c0788be7255e16a4300921f173a0f4c376812507ae0f7438986af07be0e341cb820b0a7e28ec0bf8dfa87a704941eb83dd07a60f7e5f6851d17e90f765b8851d16dd0f5e5e6851d179d0f4e1fe8ddb072e2faa1e6c15d0fde056415b821901b2233c08680f1068a2f9c90f8b9d06f20dac8158d9a843305741e687ef056e10cc00186d704a2003c00e8259105e1ea400a8847021a47542b5816f04324f340158cf9109903c60788868879b007400a931902ba1fbc15b80b904aa183c001800f09864d3465b93d10f520eac08683c7095633da1e2c8ff0a3a24021b4cbe70fd90a6e95f8a42836f06dc12191f0836f28240db846b08d2049440d82a9145d06de50c844f103622040db8467144e04920dbc8811432282423781b7148a0a6c50e83270f4e027c74c8c9a8537256404f8d2524ba34243628a3f0c9e3e4c9998a3c836f190c5044167867a0a7c1e240f1906e206c14d817f054a21bc43588670c8621c40b387ff262a05fc27d818900020ae4173851d09aa15bc1678579015e4d141b487510eae086c3af8693036e438c0788544859f477418185e9059e29f20b3c51d0442059c4a543bf8aca4af21ddc4e1048605a40ba90a48767026c1d7c169049e31742e586c6875b0f340f6439582d24c821c9c1831cc90a9e0b081ec853f0a7c35a41c1854e07021c7c2eb0a910e160218b4882530bac094437785d61b721b1c4d906af15cc5f0434b856e32dc00143338c862fea0e2c1c524b10cbe5e58a42865b003c468431d883a0d1217fc0c31f990ad625282b50e660192141c99f16a609b60a9856f04da27546828e0484db267c0a9826d0a4614744ec89d30ade190c4ee92f1027509b6702899f02a64a0417f874104da26ac8f9880b1bda055c141426da502054c17f8741133e09b417f87f713b21d640a942ff8fee27649e887f713b2054c17f830f9372165c09d42ff93ae13544d992810fee27644e982ff024a0e5c637832b139e1d2c33b830f1356057c8ea89c9089e470a187c12502a615bc1a98d59139205349c1880b1fc62d6c44842ffa5021fdc4ec899f02a647148f98ded1356055c17f866d04db27241a3826c85ff275c4d989cf255e0e348274283824a02a44778f42843317ac30784db0b1e14520a9cd4d133e054c9e88ff882a7267c5a9803d93ae00f44ea8219013e054c14189d282a7248493e89db133e088427081671a460fcc29a85791356500c8f9815313650a0e98d8e04843300f44ea8e0524fa276c2ae8301261900f601e89d31c0a15ac93e89db04320a0c01582ff135614a41878cb7024a02a44058f3711de4b4a187c9ab124226cc448803f13920d1c77f800b002e1ea217fc9211366224401f927d13b647cc4058125015223bc059805d184d0a0e93e89db23aa113c4dc857913ae1354490809f039a06f42a387610e3a1b2414189c905fe26ac8f9812523860c8c3f142ff8bf62292141c56b02be26ac4058f370a5200b47034219a4fa276c8ea844f137215e42b589d709aa248410c8cab135614a4141809f039a06f42a390f50ec20d1c38e89c9119a443479b835b1c0d0a0e8ea84fb02f71a3415c8185050500f601e89b302f6027c015889113ae1354490899f0a3a2ada0bdc9d702f6248201ece0513ae))))) (q (q (q (ReplayFast.packedGroup 6 0x493200fc40118d6011410e82a3040e15a40a6820505320a747e98c93003d0a7644084010672004420e8b41089209e41b24299843a055c20083f5002231ac022821d0546081c3b58b410eea0f0a14ac569157908762b486112789081e20084671f7218320a0c2c101fb1dd453c40cda49a032c42340458802011410e80cd15ee00744ef910101f5033610e814108ce119402286110f42136c7cd829d11020a5425284a7093e10740ab80fd002a003c16083d9040e3dac8968e1d2066033447f8847064e1fa214ac14d0bda36ca10ec14108ce11940228569029a1004635821d2202075c22382a305172d043ba8dcc843b05342f6841d1b65050602286110f423e6c14e8569029a10041668be918461cec07d8af7003a0a8c19c8017040a050496281850b3a0c1c65b820c8283055c26d91d50eea066410e40459f360a740a0846700320034022421d8fca41420a0c29d1f3622042008019030a006c00680a31b4a4754151815705821dd40009011031e372209dc8ff0a5e2512017c28324ba419a002c21d098600bc1d28005097e4a3c5994005898604ec613825b0102130c966821d000a0074017856b0b763e5c2f181e3068601cc307801b22ea12ac67a927b05d900be2618ebf07464cd2002c651263608742b5802f269a05044dc864d17ca0c64002844c8283136c73e8e5d0de6079c0a0402fa6360614017868d23aa09f413c892c805f19440078073058200bc440924d152108762618c270ad64f4412d808106822b220ffd199051507de0fb821d035207fa135c1891505095e0c8939684a7101407d424b82d20cac12586c50d8e193c355422582fe0a5400041d99c9e4a0a0dec1d9037a113c7ee8299075a0cdc98c41d9974e0a940ec85270c7e266403992a7110208647e292c684330c048cd928e83b306f43008b4b089e0f2419b8299089e0f2461181d90bea0c8c0488ba70a4e3484440874d0d3a18fc4cc80731c6e4a9c07b925f258d07662278601037a1b3c5a541bd8c0222a20aed25f013d03b600b8c1c81d7033405a408fa0f642f40c8913680e705749b2815d03b206240478073037a03ac57f8af9106e282457d83ab054205fc00083d3024a0864086815f01da2b8a10cc02d06524bd20ecc08f00e606f422780eb02ba4ef457f8af90a5e07643f783d31cca049457e84d30432058466087430e9619dc1128ae308d2043400e800f005a0d72112c0eb15fe14bc504815d0bfe0fec7018d030ac22b2c461823b12b235b210cc15d1cca2bf450482a101d62bfc57c852f0c36024412b825301721f3c086815f15c602c41fd8fb11f461aec0c7868b01bd07660ae82190d19023e49e81831ab624f4047807301d6062457f8a0915f6148c0bf83692182088c4a3408f81d6076449e808e83b34ed4116408f80e603ac0c4822d02de2bec1168aff1aba49640088afd0af61fc2039c15d26ca0764039808f01d60efc8ae41d9a7f2023e03981bd01d605743f782b719f2023c98b81d9001e086412c80eb059e258a10cc15d056e060a0ecc0eb00e6027c0ae81bd0fde023c98b8259056e33e48d587030606060c09f82f1148228ec112852f0491023e3f78073011e076410c800b0e060ac40ae87ef056e023c0c481d904321c0c135818b01d62aba158c2e91d0109ae0758b288433057415b818900e603ac24291ab045a487c1738cdd1d022aba0ecc3dd041503c62848382811f05743f782b70c3600343f7815d056e186c9de81bd07a60494039809f089e03ac307808f021a057c0788f510a161bdc38c86cb0c9229047268bbc81e306f40ae87ef00e6023c086815f056e186c67c80eb01420c6a047c15d056e25c430d407382ba1a3416e81d9031203ac158821904d601cc8d58b29011e418c0b787f1162e487a047c23f01d601cc59482e10a120bf2039c26b044a08640e981d901d60ac44c582dd03120b0c1b480f107560e4c008800b01721c0c88c91111dc23edc812878d0182053c3328f6300e6096404781fb189640021c9c2dd0312121412c839304910eae291852f17d50e4e16e80b884d7086416e81d9031203ac1e2839301d60b740ec8189037a057410c8bf7148205fc1e283ab05622ff443683d3024a262c177851d04d6004438190db203e0cac4a2895916e909ae14884851cd2380412c8cc11eb21d0c06186cb04d50f160ec80eb17ee0b74520817f10da086415881bd031246ac96a8b29280a30941e28bef0a3a3ec480f80c71c010f16831816f128a487a1d5d0c10a3a0e4e5f783698eba05bc49c421983b203ac158898b05ba0624116802b043220ac3248bf7148225148f442b1856205cc92c42b185ba07640c480eb056228ec5f78beb02fe089429190c10eaa08b2158c75505ba07640c480eb045a0864094851d218205fc64d4219844a08844bb41d985ba0e4c0ec815d05ba03ac0c187ef0432057c05f82b104b20284006831b82ae4ef490f89451a3623fc45188f30a5e02c47d188a11f610b3e0b6822c85630b7430d801d05ba076430d931904330b74086820b0c36003c00e87a88417006c3f541d9a77a08fc0de844f01d605742f7860f0d1a13649da85e700560fe440e82ef03b20f4c09241d9856219244bb8905128a088404b86e5063506f68ea815c825319245fb40eb82ba1fbc15b80eb0b2603be0c1851281d703ac9c8812902ba) (ReplayFast.packedGroup 6 0x2842f480d1023200ec01b80391ffa02840e4412180e6183c2f481198242048c12240d1806a00ec01c81c91da9028602a80d1014214dc09e810081a3028409e805501a2040472b40d181a2028409e8c3509f20c1c08080d109f2015401b80351d223a541048e8481a304f4050805501a24e04080853681a31d042ba84c907ce33ca050c959027a034405088930745028606880a1027a04641d18055006a02cc1758c55061204d429884a7024a1e540e3c0990505046609e80d10752236469f8bb081a3015401a80a10166185409e803b00723b5429b82d3038e3bc406887d90c623c1463a862f1e11034629b82eb0bd200dc01d8035007201cc9bb84f723ba12b42bc81e10c52046475280d10f261e4423f879681a300ec01a80c101a239dc2208f02841318cc3ec40a18412185402a8537023e0bac2f480a1048b07843144209827a01541d4801919c904f617585e9027a01cc104413d8c26128c09e423d8f76089632187d8843b1ed432187c2842f482c2d84213970a1eda105c1e10e41039e3e880350072039c1098ebd1d8a283427e8eca81cf1f44105803500723b6450680e6842700d427f85011e0215545d6420b807600d43948ec68413078454542078bc2100c5d8838e83b31a640ae86010c8e081c0ec888b0c5a2ab49419075225e114a0ecc2a50c2209940ae860103b2222a103c2070c8e2b8a103c6010c5a1a64152860103d64a0c75f8c7d149a0c0a0f5c88b02bb180431681378c024a0c039828302d618046148137054a158c14d82350c8e27046828afa826f01cc141816b0c0230a409b86472542057463e85631cfa0bbc04f925d046e1afc4e086d115f60e74163415d8f721eec039828303a600ac57e809f09a601b416a413783a61384300810304ca22042938647251601cc141897302ea334c151877f02aa113c03d815d15fa06f426982ad0122026c744813682bb01cc141888118fa39f41c282ef013e495c57741558a4e220430391a30b8a338a083c09910e103f60ae828281f7185418540e9973a255a025c0770096007c34b804b0ad2183c9e2801f103e03ec0a6801f009602e40e3856915ee0b6c24c8b3c819b0c841ed835080ef119c8d78073003e0ae2025c01f0096119c03991f08097007c1528155003e220415f81570eea012c03b80e9019a12942ba833f224903a60a6856f274a03ea025c77502ae007c15f8881009601dc00c801301fa03a406640fd8aea041a074c14d0ade130c962820480974e2c3ba8157003e0afc4408077080231ac38080cd205a15bc2618209258a24fc0258932819b1f9481740a780e61f5203bc01f25dd01c661482bb17f2361c4db8225143d007e053801f003a00647e9404580e201dc70a401f8bda100400f8045124a029c0668cb70f120f640078216819b029c4928cb7008a007c20081eb0f4203340b6801d0032277c007801517d231ac88083a911020b040ab933f088203ec4998a2516b2082c89640cd814e0074200801f124a029c0f580450bda081c252849f00320ea4626800f02da005417e84a702ae32dc1608be9093e029c0078161003e22041db80cd167a0a1c07d8c891da23554797820b0a4e03f4074420b9c3a3bbc8a0913b200a415c18f40cd910211040664207814e10044e641eb814e007c20086130bb6220400782450a2209ec13f930082ab471494140a7814e119420089a9014e2f0c2118465001a0e02053ccb7040e249465b814d014e2204200815522022fa48ff81d705461dd45f893a9205240cc271901082ab053402280a704c632dc4408155094a129c20e815705461dd400893a9033340c4424903306f637220aac017029a007c2f68629256628a20a0c66f03a1029e0a080a7196e15bc60c4141924a082a053c14d0026268c05384010bda3c9422440a78036007c0a680a70c2a0aca053c01f029a0acc051814d196e2204053800d002608140aa8141094a0a8c3ba8dc9202206a48194141829a339a053c0450f42249400f827f240a07ac877849f0792084c26f80a7053e144c50682b51cc1041e2528b3a80b303f44244045808a0a142f1939a808b090400f8059008a119410e40598482007c233821c808b016402285df029a129c3d9801f033208f416040458482007c200810702c208744e68623008a05046058241029a096c0e8822913dd0506293823d046622044a98a671a12236a022c107001e0a14022828a820f090400f82850a7a03fc022814d08020a8c0a083f50566004c1d4856f16b21f94828918120123c2c08382088283220411e8241003e0a141518b41008a053431189970016050202cc241003e01620ccce4f110244c4086888104f20662142c0450482007c0a680590036007419c801708fa0874708862308ce04d415180f90fca24c44834059829a10042ba805918d600644cb4279a4b64ffc79e8284843b053420089a90c4611f45f48019056506660cc859f0af90116022856f02ae201c94142078ade4a0a022c5df278a055a00fc01f0ad2006c009937d196e007c00d800d008a11941c04045803e006c00c80a3054600340a68b410ad218442f68629083e0dc200fc0450bc6331c103801f003a003c7e987a91139007e2b480450bc610046358295040e0874151801f0096002c00b8fd316820a641a48881249a09e48d9844c853322049c091b904f2)) (q (ReplayFast.packedGroup 6 0x4b6a068c92f1639014e039830880a30a0c0398a44809f12c4517403d89c218ac0398051009e05d49dc884501a218ac027803d00a603ac1a980e7077503ae068821b0c5600f403989d10a36310c3a68693110206e4016880a81a3013c315803d00e6138407a851b01a2267448f8175108a0432068c68d052218ac02893d1007a03d428d80eb009e01cc42280d10e9a1a7492e810f14b200ac12788c1012a20d2087c073009e211434682910c5600f407a851b01d601449e880d10e9a1a7492e84e102ea4204123824f0b9e42941a3810f04422592087d1d5089e18ac02893d1009e00f40398cb717a2027c32f89910056239207ac0eb00e6274407a804f00e61384579896d02d605d4086c221210103d6315803d00a603ae346862b00a215742c9922281cf42ac64983611bd503466608bdb193a25ba029c51b179d013e3158051009e15bc97880d1258a15bc03288750b7e014c0078c5281a34b142b792b10de61464102801d1591013e02793770c560144039868d057209ec73c826d0c56014403982b904320aac01e816901a24f4407340d18c5600f41a9874d0d3a4974130404f8c560144307804b029a4fb4255862b00a20534261862b00a215bc2708d0500ca4b1402786f3030a08040e884df05020342073d33301ce0c9c5b540e798c24ccc5ed40d197ae02ce039930c80ef38ec0068f8080a32194028805717ad014601e8bd3110200b401e852d04e22bba01ec07717a62f5c1dc803d021a2f548f9868d0522057c039826d17560494432826f00a228dc10c809e807b2cc49e8830f17aa01cc01e886523e603d4346829102be01445d5809f04de02cc51b40c18b1e0712059c3010ad6001427b92f1098901fe120830100e644bc0c2820c80ef192457740519aca2eaa024c19d1f4d00fe26092cc807701cc15c40398a3a350201bc9b7113600fc49340138026191c3dd403584ee40fa009c7bb006a004c3d14035806a059408c8282806b01fc01b8035007208840ee86b90ce602cc087401380261e6402487cd0f7608f43eb805100ee00dc01d80350f960ffc69880b3829e1e52028c23d00e60a0c024807f024a1f3401b803b006a1caa024c0490fb2014402bc0730505014611e805700fe00dc01a87bb01661b1c3398051022102ce0288d0a80af01243ec80570fae17a40098217013e1eb41718c1f17660c0412087b1251e02841658141224e29f469b850b1315028660f8487251d01fe009879880af004c3cc80490fb201cc14180511102084a028c073050602543ca40498c861eea009c7d701a21f340288013023a028401b803b0f461eb414181e10c3204944f4872f0d86242a009c05105ca028401580c100920b4c02b855701a2004c03f9231074615548ee83990fa901fe02480510bd2185408e81e105ca41ca02bc0c100a20124169811d03c2004c3dd80a100560b9430a85e9007600d402b80b31de201fc8398ea480ff00ec01a83111dba08b40a38085025a19d46c280eb1d6d015e0288049023a078417286150bd22dca024c0510482220401b803b26c2012429b900304f600540058ff11fd2063c6e040498026014406882e5009204cc09584a918aa0e8a024c0510482046c06880a1005603042ab91e5080e15549b0811d03c222043dd800b00ae005c024801519de056403f9295023e09f4073411f806e3f9c18b8cff135a1e7a08dc051094e004c9b4895d01820284015929f05a61bac56187d48027014408e811b05ca18540f080130a6e047c390411b8142014401580c10482220406886150bd2040c01b80350aae479400680a3080e004c00d811b1b023a0c77282d31cb614940ff8e9d1dda083c775411b8142014401580c10bd2090430a801b014600342a782e50236481499382d8823717a402880a1005603042ab91e501a2101c67d80e787464e04449844b08d21ea410e40c180a2090408e80d1014200ac17285e9237a0b5c08d827b01824dec5028cfb0746166c07340c180a20284068811d005617a406081750aca136c67d8b9a81830144172824105ae0284068811d023609f48de802b0c2a00d401c81211ce23abc06088590e063b340d08d7c8183281401a80b3007248c474d83a301820fa49b880b48243048c105411b84820b948de83bd110200ec01a803921e23b3c9068123023643cc44080391eba1f6414187cd09621f2c9b487950132049208ec7bb023301cc11240d180a204643bc80d0823301442f481e1090103461728073047e389a03fd26d0b7d014611e80a101a2224c08c805109ee13e40e7830300ca220401b80391cae3fd403e808104f636fa028c11901a2028401b80390392395c028811d1faa01fc1a6411d807200dc7fb8e571126047493691670b85047601b8039045a3fcc188879d04461efa028c119014203440e48e571126047409084bf00a24aba090c119014203440e48e57023a18d4449860f098a128c090938500a30144032412184e617a401b80390bce0c0c44082751fe904760508119039218d401c80371ffe01cc08e81e10ab5047601b803909ba1f447fd8503030a3fb208cc0a10392034409080a1023204742488100823b01cc30785e9006a00e427b84f90af20c0c24988811d9e481413a8e710bce133c2a881011516047408b80b31d3603043c7809f0f2e43ac405411980e60782068c0730c1e) (q (ReplayFast.packedGroup 6 0x3ee07d8caf256d03065488987003e2cfa050c1250142055c6c98073102202a468e89d709c205a47988175225e061428e800f0245028603989d71206026c6c980a902ae3d0a002c601000a4a6400280a1054a01fc3bf87450a4e18040398cc1015705a494040a19226001402dc60125060a94039805d0ad6028497880aa800b0304489805b00e641a4060800504ca01fc3bf86c1023e05a408d411f8c0201cc3d88e7d00f5030630083a72505016e3008786800b1804941800503b20a941d38912800b1804039807f0efe1b4c00288e918fa39f4177805b158a047c48c81bb01824a0208fc5630b1e1dcc5a640c18e7e027a02dc8e9000a39f4060811e805f15bc1758b89127d0016090807f0efe1d1429386010c8e4a6400289131a420c8c02d9074800b1804941807f0efe1b0444080730c1e00143e982a7005d0486300928300ba047e445815d122500860108070823b28ac061924b049100a67c382ff1c8d009e0138028821f25cc08d40e788e61b7a00fc8b7003d037e12c868c803f309c00f89b900e2332c93340dd9632283c17b8a60803f15cc0738125003e027c06e84f3273605840b783230506210492e86c723aa19dc22791c31bba3c44916885f0fda21940a6938281bb007c2b984db03a20374173810f002e341a06ec68d0522475422780e7003e027c141811d029a0bac06f80dc823b007c26d857302e211f4257401f8ae6047426d801f1836006c087411d8ae613cc0b78121003d039e1a1814081bf04941fd87dd192e497a06ecae30c860c3c5e040a1803e41a4152807f03da1dfc0b0813280bf0c3c31640219852010400f805f06060aec0c382a509ee008202fca25008303742b9804100bd009e01384ff09fa4372020c0dd0142010426c8c730992184c073404181ba007c05080df23aa1a340c2844100820ae206fc62d01bb007c0e880dd0ae6037c38681fc81bf15cc06f81f30b85037e2b9801f03a21c6c06ec573029a017c386939081574b143b440a18ae62f7a00fc11d003e0d8c1e083eb1371017e98191b4803f05c41718573023e03745f084d9030a178400f888100be12bc191813d04523cdc00d80a124c611342228159089e02ac346827d0286487c14180df062a20da06fc0991e222524391868f01be06740d48f448287017c0f7819f038e211a09ec573095e005c102411f81ba047c9d985e10f49047e06e811d023e15cc2e1411f85c6079c44a85e50f4903761ab88ab09b204f406e81850ae605c449584af03da00441a1811f23aa2fe45a084570a5244aa08fc57302e212bc1a1812500360044191884105061bac0a18bb907f6047a0a1c44f0506050c04d88bf046a28642948948828723544798bbb114504f608e88ab115a4a1a06ec11d01ba3a64455928681bb047418480dd0bd629f426c85e3030a04f41608ab2827b475409e92e5083a05060b88650827b47cc65584aa81bb0b8c2f184d90ae64e9405d88ab25ca037208ec005030639e4002818301660a94614811c82671b04017411b82360a0a04ac09501c5048e40780a9196104862b992bc8147079c09640a18fb6001600280a080e301741d382a500e60ae434680a326362104038411f947a11b4480411d857601c6197800080bb15ac45d8c27010a0172037c1250506027c04c896080bb001402c805d00de4b9202ec0710ad64bc402e8a890b85017602e891081b7222c4bc405d80e6028c14483a700ba01cc03c405d800a22041d380730a4e06f403f811d0efe1b0465581ed02c20172051d31b030901c602c800508e1017608f85c9048e272a02cc05d080200140518059196e01c49b5856b27f501c6051805d074e01cc00282a500e210041668be9057630a400881570eea0662038c07300ba001415d83a7054a048498d81870146016426183a500e2036c61284f7060600ac0ab8775243d036e06591d70f5501c6005801100e101661d3805d000a0a9420080730032003c00e8be92202119c0eb8881057e0162051c8c700bb309c02e833726323c8202ec0a300ba048c5488473001a1b7a051c0a3027a15ac09980db025504ce00a924e81b7048c2b5805d22721864080405d8ad6048497881230b520e9c1d2813d0266017406d8b41110215ac9788a892261036e0f68527001e22048989135227e3dac777913b07aa46941d880da827b15ac97892cc826701cc16081238ad604cc0918b4e826f03a45f383c306f20d7c1088d9c82470d0c253856b024613c2099d1d50ad647cc09083a7279a183c0998721083a107c2578015001e02ec3d4895e826747542b58d0500e605ec17641238032050a090c3a70ad601cc307926b0386059c176411f82a63aac833411d916e23a208dd25d013d01fe29388810c7e191c4748b0300e60a0c03f800509862be409b89470096049408d81550a0e05841bb92a08237191c0028af9026e251c0258d6880ff01fc8338527110218fc3238b0300e60a0c11b88e915c617cc3038833037a46342b182931a0a2be42218afa80ff1804941928b0602191c2938601110239f42ae811b000a244c0ae807f128d046e0de873080db15c476b4013802601b208cc0130cf502de00980b68197032c437411188e6007c23a410f82de12ba086c5a30a1903d69b281b081d70cac0b48881049617342e784eb24e6104a050c2e31e36028410c40e7880a) (ReplayFast.packedGroup 6 0xfc26092c5277226343968073124630a44b99299263e0c9c630874d0d361a7494080db144249740f28091013e3bec9514037a63634b401b84c5277200bc49140378e5a34b468285630ade4c6c06084ad00e6130c9dc803d25324c7c49183270506036c01b816b072100be316928300e64a04017816b0212036a017c62d25064f4494c92830c5a00bc039928101fe030461485352786342414d8233119608342ae8184805f18b4941802f27a24a62017c09f008600f4316807325024a0c03f811f0aba0bbc01786d50d860102017c62d00e64a0404f82370c1e208496192a301b605bc017407f8c5a01cc940823701fe030428d8c291a11010e316807325024a0c07f80c11d7e4fac25f9127253215e42c9804305de047c04f93330a361d0c68a86d1071646b40728c8a80874a643168073250205ec021892900fe4a8a07fc179023e18b4039928101fe1d8435b803881ff03fc941862d280615e40f1929902f2047c039928103c22c941c5811b013e30a40ee411b81fe4a0c31694030ed2078c94c837f155a01cc94081e102364a8c4418323078e020498341e381fe18b45c6928281ff0dfc5568179023e134431680732502078407f84eb03c64a5a0bcc62d2506078456185931a5a1574396929902f24fac28984ad263e00f40f48aad01a61124143818283d33a3c9918cb883c702649dd41e18c5a01cc05541dda4ba1b143278038808330a492e402f8c5a01cc941856f238a4f3c94c81dd124601040e88943005d0776316807318522ab4940809f046e321498f41d98b2a16ea0ebc8590295058603982c080ff03fc4418aac806f01fc7eb931e800b001401b40cb800a032a069c00501a501e60028078823f00145fc40ff800a218a03fc005177d01ee00289fe80b7146c060404b880600f200ac6150482051a002c005002a180408f88e8802b1804316805b000b244c30281eb0c0201ec00280150bca03fc293807f0efe1d14360804b0546058427385cd0d5a1142025c1d7002a17940028161102e07ac03d8403040e0ea4293803d009618040ec838d058244ea0ecc015000a07ac0ec856f00f6081c53341d983d600542ee93c50009075e00a800503d601ec10381d701ff001400a807b03d60a941038264802b076417d801503ae18040554015800a01ec00a82a3094e01d40f5401580fe1dfc3a28527000a01ec0f5860102c2139c27684cf0646075c0ee801513be00640ab82c1176203fc8f141dd803244020ebc52700fe1dfc3a28cc113c1012e322804a8223307401e404b80f6191c5698647000a01ec0f5807313362b3c8e2804b0222294a025c1eb09c24714025411180f60994151870700fd01ee002879b04861804160807b01821a640f58575094a058c088836480f701ec00241cf892a00f20e3d247007906e658286431819067e05984f708ce0be413d928f06a6007c039862b033e216464982fd0646108409b880b013e20dc43382c91e0d067e00f835300e64e442e186230ade05d4242800b00221c0c3d9819f079a06e20e2c3250181070e3c583db047106f62b6815283633bec01e40ed81da04aa0cfc1bd033e0dac1aa8eff214a076c88a419f833e06c41af8ef903b642820dec1bd037e0d64887909f03b63bda0dfd1192156076c78541bd9dfa444c0ed90a2837306e4823905106b241020dcc1b920860d7c81e41b986d60d5482541b1a136076c77a41a183e2202a0cfd11106be442a0c0c6230855021e043818080eb021c03a4093810e024a0ccc0871b6505ee0438e5082ef021c61e4171810e31320b7c0872341059e0438a7c82bb021c47b4155810e4a320a9c0870c51051e04385e6828309dc92d407ba39601ec198838280f7050419884a500163c5c78a806d0c4a003c006921300f5050661d800d066211ac1c44005800a4a2a099ce7f068a10845b441238a420302090c08719f5000e07a8002823f0e9c316411b810e17e206ac3ef0181016619480c0807b4c44244801f179a122401e81be809b017c02c404b800a035418084f723ba165c02682a313be13141ba804b03c605da026ce7d0602477498385970c2a15b40218709009a146206ac2651225021e090800f0282046c09080870c3e17ac31085e90c3a17bc06a837d0b86002c10283cf0266208c48e812281ab047c06a811b0242021c2f586210bd218742f78ced1046002c102411f8242003430e80870c42051c102811b0bd617a42f7811e8283054c08d8121010e187c2f586210bd217b430e85ef001e002c0d68205102a050408f41538f8a04820a3c00b0241050e09287dd050505062f685ef0151048646b8120827b149c2808bf8824321f46158d35010e06bc68b4087810e046e2f485ef1852235c2938d34810f17a404385eb0bde046c09088228237021c08d812183d208c208dc5e90bde046c2f585ed02ea22a42388cec810f021c04285e90bde30a408d85eb0bda0b0469a812110de001429988770c8620e2090c5e90bde0b0405d8120824717ac2f48fca8243048464a411b823646ac44081230bd617a42f7807b19ba074c09e888109f610bc2f485ef06a60b043bd8cc51a5e34a41ea8c81069e349c37a8667003623846ab413d96b24f72099c5eb0bd217bc414412390fa046c2f585e90bde14e49ee41219856031c662411f904631da08dc1e90bd617bc0ba89730ba9)))) (q (q (ReplayFast.packedGroup 6 0x18c0338309112a308409f80bd042a048407f844d232e2c340b9816d025a0dbc0e1806b041205140458269016d01ae0b7816103710116010819b01ea060c06f88af017207fc001834b02ae011400f801d00d61f0409288ff02c201648888e33032a436a035c02101ea014c03e92531c32094c030844c808b0b8411f819b01be22bc001842f03fe03d403980b9030607cc2268c21247a01140f3822c808b055c3e08a2b02b625140848045040a08243e386890d0a1bf410580cd02fa04e4035420b9c82065488b420991a63eda102cfb12182438409c87c7043e1a1403541f385c208fc0cd80df115e000c07a80730409037e06f80208337008407a818300e60364189800d000612140f48157243e04940cd801f24b2356c96a85a303e5066e00d88ff02c201640cd8e3283cf03d40f3807c840f1a34010420584a63082100d39d238107fe006800f01b107ce0ab921f04d64e54325874681db03b40e0c04b0381011e084804683e312a40de41efa4564d0c47641ed977212c45fd41eb9b3e3e1c0bc8f7e83d332dc01041e5973e230a0dac1b515e9078e17280bd0096200a0f0c8092156064c85241dd83ba411c82881791ba107760ee8193035a37520eecdcf02f6412a0eac0e917ce05ec0d6822e839f333401041cda3aa0082082c8ff020a25120e5c0210d1a47541e982b8838302bc0e741b5800241ba060c355018106b61af80c0833f0d6c060419386c203020c6c36d018105ee1bc80c082f30d9c060402d805a03020b7c5290181058629a80c0827b0dac060413786b20302099c373018104c622f80c0823f1164060411b868e0302084c53b0181041629680c0820311dc20340ff88ee132207bc477020100f61cd803c81db0e7c01e40e7874200f2072c48d0079036e260803c81af120c01e40cb891e00f205ec0f7007902d6251803c815f127c01e40ab880a00f2050c6130079021e4408fc48107000412e40818002501203ec07325ed01c644086a880df22040da406d894a01b202fc0011315017644080d6809b220415e40479102041201fc881084d00be26c8014804318b40009282800b0c9c0604001800a00049e88021003e00bc084807313ae01f45f6402f8042007c0178073007e052c0ba403f807e011c010801f005e1c0c2e193910c4601740d688ff031500fe0008021003e00bc9e8800500e604240e68175009a00fc023800b00be06140c5405f879a1d1c28e81d480bb00140c24047805e0014023404d800a00bc3818046807f0004010801f02124754017804d1102170c9c886230ada00fc06980c102661ecc3d44057887a13da01fd1d5089e00f40398071050500869e8800111024a64010892302121e1c04f803f01b50086000802100be0172017c001004200bc2b5870d00b900be9e8804d007a00044408005005e0e5c03791d5089e015c040812517da020c04c8d61013d020e04f8801038220e2040c07100fb027c57e8bf5114e25d2038c169013e049411b803f049a1ffa037c397124600049e8929900e6220403740698f520302017c39700d2248c01792b900d201c403cc0d3070d01c607380c080d301348ea868d23e6119c96f80c1098a067a026c0010042099c00280730c1e1dcc034849f010e01e4026807d259a2a2411481770102277c0c282ed00e205848ea91f308ce02ec06082fd084203b409b819f016a359c47d85350a5221ca026c01f009901f60008069010e1da49e8849f0b864e44050829705fa01f404181310a7902869c8800100d200140c2807313be127c07c8193058247cc3d9804680f31704000802100d216ec2b5856f23ba4f442018773000a01cc3078a89030a01c413a84df028d01be04f80db007e4a02034c06f00d215bc2b1807880df00040108069010e01cc2b585630ade22048ea868d089e028413e80ab1a3e11bc018806e81570004010868d014209f48ea844f00d215bc2b180730ad61dcc44086350b822a2403740a180d215bc2b580010042158c3128623000a477489385b9017606140398881051e08cc050812513a602ac20b8ae2815725cc5db82df10cd02860398175050602842428c5b0e0602ac28e874703150286050848501571c0c0d640878ee60192037c2fd00460c8c141809f12e6049403784150ffe21ac009886680d3170c00080210ee62a24034805d05fa4f3c000802100e6220402e83230156113c141809f12e601bc11b886b0c06219a03cc00100e601e2038c175031901a62e1877325890006084807300e205d44208087000a061c059897300d24214846813d0001021e180934327a24a3c8ee802b010e4e440328085048200140c2828f24ee02ae1c3807b8dbe0302021c00d07ea11ba010c073261a0082020c51d015d00fe0b5925d0d8a1afc33886d1046e0b1201bc4bf007900860398037074e008201bc073124602ac4918005023e122c0399281124622043b7925d00f5001600285930b8100162ae859300e600143468941261900164c692990e5a4c6c89785931a5a01cc00292fd039605d44b98c29008500160398037225e263498d8d2d124600fc2608a8902ea25cc936800518524a64491807f00824a0203fc3230705010e16085428083180c11b809e800b01cc614859327d64a64396855d02f60c0498f8069017a422475980cb076a4d7c0024037843634b4060931b006e) (ReplayFast.packedGroup 6 0x3e749f2819e827f0c340a890a5027e3e8a0cfc00d1e9105460cb85b520ba3ab40a8905a831b002c3118625113100c60368001019a08b41c1870301a6011c4ae800b001a04ac07b80db006201920a1c2070e06002c0b2827b09ee3514006812a821f03d44b9404781ea055c0548047079a1ff47a18f35021e068c79840cd819a4c64036410f801e409a066c06d01a603d406680a902ae35741c1810f028604ec79a8f3103463d0a09dc00101ea396409d8c7f11fd050e0008b28821f03d40a140cd80da0e0c175800100161c0c44c800f10c101d607a8283277a04940878ca3121901b6034820708de000407a826700161f140b6800d1926003c0c6939d010e02ec099827b0316251472c8109019a01d40b488df00da23fa0cec3430eb50596103860f04f6024c8ee40e381a60492043c1ef09ed011e0718047028602a40b2801f0442074c4b9808682cb08840e9822d02ae3cd4324870a81c7011c0a181d30152202c0b2822102ae021c00f822d155e3cd2043c15703a605d47a48f31045a00043219394808f20dc440812502860a0c0b2824f0d8e195433b8cb315c60654016808701c627f448680590b9e23fc00f80470e15066e07b81212739063600580110f8a0034446413195c6227c42f40b5816a04c2094c0010251057e01d87d480e301c404f410f9082043a05bc4b1000901ae27b827502a900860298021001a01ac00d815e80d701ac05b415f9c5e45840bc91548167049402c81c515990086029800d0165007e00f8020829706dc010413987a60082098ce3100410186030802081fb11a401040b3956a014a04ad30d004100ee01d820680a700847c38053012a007c0598d9f033a06a47ab8f4d02c605d2059c0531f0e066c95c8f60812b014c7c3822d02bd014e7c3815f0042014c059814b031a04c42178f87012a4b3466e8f3f02760bac4ae8e8080a7052c0c68053026210bc7c3819b033e3d8404a84cb1f0a04e407e81a7816a01561758055026906367c392d502bf066c7b0414b826210bc51c80bb029503f60ab93951e7d014e0108131085e0634103829100a6049412183fb10f6007c15c91d5089e1044391869d01fa057c2b785c30452069c37581d900c9069e010887b00a6090c00f8131040e057c2b785c3045210bc17c8065029704c40a581b3034d057e0ba89731e9904c6010813102be07d4010813102be3e1c0cd8f61012a2edc5e0852f00022ef20cfc19b23563d820cdc1af0346367c0078f4c832b057c010418d804247cc098413989622fcc2978c04826304c47c340958042007c04a41319efe07ac09b80111ef5025604a84d906ae08b204ac0951b3e3e1c0c2819d1ead025679b85730459023e04790ab032e4182029c62b050603d404a805302720c1409880d88273058c84a90d70322453a029c0f50306003c04a80f500a6435c711819d229d025604a862b040e04e41288255001e03c20bec0f50b21058e07a8182827303d40c180f50b22036409c9061215606740068de4827304e487181a9001a37f209cc191031e00347234131826204e40068e22827303d41844131840e096407a8183026241840ce90aa8263063c0d490e2823f1fe4010409581ea18ac022803f00121644711802d0149021e098812480eb06fc47540038006081a026c02108d6001601087d5003e2fcc0b0802110e21f5400f8bf3012a00145bc856d027212940f48bc102fa0a0c5818163005a01344bd8167013e021c6008ac300ea2fec9ca81570236373a04ac021027207a40be828310f21f5400f8bf310e2047c1ca818d005a1a2c04f8e9912124e5404a4139804205f414187d5003e2fcc092810702710636010801f17e62c0c164808717f62b0c600417d81ea0024022803f0b2221c40b9c02d1c51047e438811f178105b6008800d0221056e0f481f482b347cc0104145829a0cb209fc437215d04e64408059075d04ce4278dbb026e3a4c60b412d826e03047c340f39292095c07940ff896223ca07cc97319a203340848161121d033685090ab01824292035c13300d5028e051817b027a06b471540a3814638cc0608e3a816f45c40cf8e46814706340c9915a813b0b8c17283cc811705a4154403f80e6011418240259f4221c2004c03f001603d40398045060a000c00788f9001a1f1464981e9030603e404e913d0392022c64387bd0fbe0094004409d808a23e407c800303d2324c00887c5001a003c00580f500e60c14312862705ce058c0e4808b190e1ef43ef8885110e00940e290348117147c17a86b1105a025c2c3403f801603d40398045060a4b9c007800d0f8a324c174818301f200fc3588881126501ae09b8e34808b011406c808b003601ac04e818f214a067c850409d80d6011406c801b03fe38ec71980c11c8d01ae045804503fe06440ce8de3026e0272022c0f500d601f402281e7014608b204ec1ff01b2006c6f0408b83fe03d40c1809d016e37e4045813701b2006c6fb40b781ea060c0bc817b21b90276700809d21bd01ae0ff80f5030612140ad806b0116380404ec19321c5022e0bc8137003a37da035c04503fe03d40c1848518d209645158003085e056c05c824300d605643e089630116065c0ce8137003a3832045c1030412022c3e3868324120272035c04503fe03d41708183090a31a412c8a2b000610bc11f80730172)) (q (ReplayFast.packedGroup 6 0x1a421080bb02423a6494d8025016e07b45de80d5024600a2026c1590f89012e0e7804b0e060082025c04b039e0082025c1cd01a6002c20d8ca123da073c0f4804b007623b4099807101fe013200ec03b02b2019c00e8005039a05b4034842103d202ec03bc0570149007603381e914ae0072033c1e900ce1f1403b8005016e056a033c1e911da00140ad80b700e2072c0088005013e07a40e68421010602dc0128ae305e6019c0b08343176d020e008807791da011e03b804722de05ec71c4077a30a392c0c9917680e301c48c2915f026e45ba038c071027a06b48ac4071a2ca03048bb401d82ae129c00d87c5038e06140898117022a04444da801d0909015e0ea805701d101be01f80c90af203ba036c1630a2501863208643142100fe3218083024a01840b7803f0afe13ec03689a5107e026401680770a06503c008800d025a3df2036c08300c207342378061010e00b400f816f007e01b40388e3b028a225a036c083007e007c09280610b0a18ac2bc850320de00b40b7805900da275c0b493210d4e01ba043c5850af201b441e4083906e01840f48ae3023605bc2bc802d010638ec64985c0810701840b781e915c6046c01f802d0b0a15fc58a89a5033a2c240b480719c76003c8524061807e15fc2bc8aff02b2500c0e6844f003e049457c8283106e2b2c268851d055d00fe01f80f5141100fe2c2857f09f618ac133864300d601c4022803f0012020c0bf816f0fce18cc28f80dd005a018472540838012099c01f804502de20fc068817280e3190c2bf8aff00d6190c1338585003e06545718071107a2c1c058817f0a3a058c03ac0b91f6101c62bc806d8ac616ea035c267012900ee013803a802722040094035806a081a033c28d040d018e44083b280ab2204716405391022b9a01bc88125a100ce44089fc80632204070402b9102093a011c0f5007d006e01991d70036188c2e1815f003600cc8eb86230b8600c200dc03323ae018c013805500c6009c01991d718aa006c0a985c30c22176c0864021870601a200dc703003600cc01b806301ea05d48eb87030909006e103806304ee09ec0198157003600ac16b84dd0a9a143200dc20700c609dc30b8033006e03d40ba81cd23ae055c00d80d30f0201a420c8093028e17040d2401b8066018c01391d71172081c0e6844f0066018c00d8021039209dc13f827b0c2e009c0b880230faa185c031803318aa00dc56181bd22ce01ac440802701ea475c0ca84cb0202019403380531c0a41bc6958c790c86004c4a34053804e03d40ba808d04be0f44374814924ca18ec08c402180a6220407a802707060c8c70287db12c231e200dc0910042006c55a80a280c7060c10382b902ae0ba4031870300d90126515811d018606bc024406d840e0ae48df80f080c7081c03181cd02ae0ae4039830902720ba462a80370f8a48dc0a985130b4615b4035c34500d1018e561815e806700cc03981d70fa900ce0eb8033040d017e96f92a480a7014c02bc057035a05ec6ce40579b46064c7c04055a7221f52023c1ad02f2391201bc03701ea4fe201bc207003e00ce15c80318faa009e0e68207004e00cc018827b00ae0592019c207004e11049104031804e07a401880470066113400e801100ea009c0f4803101fa011c1a280370336007400d8011011e1212019c031004e07a407e8047003a006c1a28011064610fc90d8033095201c2019c02703d200c4023801d002201d2018c207004e03f400080f500d2002c3e2800d1926003c01880330bc2178c0b2892d060209f42268635006e144c07b84df0256018a019c207004e03f4034800f0062324c00687c50016000407a8055006613dc21e801502aa03dc0a0812b00be018e2318d6f01f100ce103802700aa03f4034800f006200cc0318c93001a1f14005800101ea0c0413a827b01ee0554288812b087a118c07c8d6f010101561038037015601aa023c01d0063009c0009259006208b466e814d092e15cc0418996806349640138031029a125c2b981fd01060742018c02703d203f402384f7087a05940184047840e009c07e81e904f600c624280470f8a063479b4027840e00c4008806d00aa009c92c8087000208b496a84970199009e018801100da0154044801b004d022610380012356021e242827b010d009e018801100da009c02a808900ea257404382070646000413d8071090a189c66e8e8080eb03d40ab80a900e90226103827d010d0156018802708de01b4008833b00aa00048d5822d003602ec0d38075800203d403a87f510aa14bc5f381a080eb04ec7a18d8f03523cc202ac20700620044036802708de0cec242827b02ca4d0c27b801b0196035c072805500ca01d40ab8017011101d6175812e80ab081c03680310022121413d802702ca006c2f083f9089e011c4ae812f0392189427a807500bd009e03680310022000407a80d30832108420e8165090a03cc10d822d23564b5466e8055243e07dc4a28e59021604240f0816911fe0cf492c8d5b11be1684013874680e3081c00080f5060209ec242822d2356015490f89451cb201c447f40cda4560202047c00123563374095406d803a00c60369319040e01b406980cd000208b4023895d07061c0c0a1818d095e00c48a2810f011e1c0c000822d031612bc087800b0206099c09f90791d62) (q (ReplayFast.packedGroup 6 0xc4019818f00422f9c00c8aa48043000c0138005005a065401880f5007e18ac0ab8c550996008412491d70052013c7c580c31f9d00860ab82e9000a001c0488019024e00840bb8a828067000c0ca800721d243040198fb1018e030c80f8f5902ae03140938176806703d405f403181ea001410d8021012202fc024402d804e03d4030402b800600bc01380f5003a0654011817f0c862b8c0588af90a3a01d2011c02701ea062200ec03d003a009c01180f50486061c028802700e614740bf939502ae407a011c043003a009c0118025800606540044023803a009c0398c05003a009c17480730a3a1344002800703e200e400181951782380c5bc401d803a01cc5fd401d805e004c0948bfa803706540014005823e0012004c0730022002422a81aa8013002403988508013009441b4005805e000c0e680fd002a0004004801b003a00440098ae301ea17dc1fd8af9141202c40028afb15862bf4269801f02c602ec6dc8da9032e064403e8dab1c32369a00fc591013e08ec0fc8054803b190c00dc02f036a00540008b030022000c0e68015000203f45e080030012073400a800101fa022c14180f500a2157c00d856d000a2fec5618c0109a601fc019930925c208ec0ae8c7880370024045828301ea014400a800116f20cac689871f0e46193c3479233000603d400481cd002a000407e80b100624e545fd82e9237e02ec2848dae8013005400081aa800b13ec28e82d08007001400a802b008a01cc07a801f008e012c00188391076027c421801d1031000e01580230012012c113801f006a0ba40f8801b000600b470f4035806a012e015804500e605f2023c02b008a01cc07a8591005601cc07a80fb003e00440238059000620e42b68d710069011e015807301ea03ec00f80230012011c17481f10036387c8a4802d02c220e2023c837006b007c0158023001200b401a815702c223fc6e540358056008c00481728067025c01a401d807e0072015c02f0026001600a80010009000e00180b28037000c1a240058c860012009c003050604940da8169002a0734000844f0026006c02c816100c64a4200dc003024a0654571883107f6104401587228027011c0da8033002a15b400d87690ace08ac00983231299010e2d480148067005402181b505062b2c01988c28087010c01d8027009600a40268afb000606545718125039a2b0c22791c30e3247645658b030db22bf2026c00320ea06d2025c003036a0494009832b1595004e02381cd1586113c0094047804e2bea021c1b5002a000c0928059004e0a0c57d8acb039a2b0c2278afd002600cc2b788c30b7600a42bc816109c900ce0018125013603aa009c00315fa009c57d801b0f720494141894702d600cc02980ad0122004c46181b1013d009e013803d805e06d2013c027002100e600187da804f009c01e8283020e00e201ec283007202640524027850600e404d851d00d60004013828302d2052c0f24039850600e414181690e9a00ae34e802a806f190c5054035829e00da017c01f002900a605080b4804b000c092845515c5008651580df0909007628e84d100b9005601d87d480230494001c04b009a31ac02580210df6012c026802107ea0c8c01a803d03d205640018029003a185400a81d305c629cc0cc80bb0022015c0ee880b1bce04c447f81051b2645c47e688eb09a610e421a8784802b008400a804b139900560258025003a00bc02184dd002a4652017c02503d20564001804b003a00bc04a40438096013401083f5006a00f40ac8029003a18540f485770176054c00881dd00ae23fc02d8105013a379c0b590aa804300d401e8025039a012c00e86150c4e02bc20e80210016003c4308043028e1374100404383d205640018043003900d60e68159003e005c03380350c460c742e18c93004100d600b804d004a00a4025801d07ea059c02380350b8216542878064806b18940128ac3003a16e428980350305011e0f48025002e019c0ac804d01762b0c00080290b8616ec649859509960e9402b80cf008d019e0f4802502b22b0c001801d094a15b414f83ca802f005c005802080b707a40ac8003050501360e68421001a0082021c241012900f60e6801d05ca129c014804b0b4e1084597402582b20094649802502b2003c00581e9007a007402681310e8e17ec021811b214a3bfc88a81db079a02746b7818103f6059c6c981bb128a15ec0ef404d82b20094014804d00b6411c09b80112081016e014813d035a004481e404d8052414482580c10022410a021c12300b6251400f88fe807b009401e801d05ca129c014800b026a10840e6403d8096129c01281e9084a034c0214025839a056401e802903d20084210803b11da011c01280bb00ad00f60ac803d03d201a402680290042077403d8421017604c43a38057023601c40338001010203b46f3407182de45c2033c1e900f600a40ee804d272a02ec010842100ed00f60f4800300d207040268029003a00f4073802103ba01ec14f8421128a02ec098874700ae019a034c04d005207a403480db07d601e40ee8131272a1d1c08d803f22f645cc0bd8e3c80d307a401d84ca80cf046c0918de722e101360f1801c805300740268157094e0b940e680d300d2108401480bd025d00a601d8157003a0734069804d003607a462a922b008e) (ReplayFast.packedGroup 4 0x76000c002800b005e00340088017000220dc57c8b031412006c0048ae3017e02c40e6837d002a001c0378acb0656344c67e80411f921c7c57d858d0ce22c9457e400d81ea002e000802f002500063218003005e001400681cd00160054561800101c60df40ca84fb17e63c1c5e0808b050603d400391bf017201445bc800f0162017c1d28856801b00bc0018019004e01cc008800d032a001c012864317e62f045958b78801b003400cc1290665003e001800505ce4c648a1400d814e009a003c0050006002c2b6876928060034042800f0456036419a82e7186a080a002c02f000a004c321802f000600140098283007a0054000819510e200440458bc0800b000c00e80f5048600f400c8015158600040e6844f032a0014003801110e201445e08c010abe0fec269801f05c201b42bc807d03764d643b0871d1a26340c5bc81f1121100763218003014a006400a802101ea00f45618001039a113c0ca8005000e004457185f707f6282457e84d3003e0b8403e81bb26b21d8438e8d131a062b2c0f888c280330064064801c804303d40374019803a0294017802701ea007401580190a3a00da00cc003003a00ac0118195004e03d405f8003000a00b4013803f032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34677 : (runProg 6 (evenMask 217) (s34677,get4 s34677 0) p34677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h66 h76 h79 h84 h87 h96 h99 h104 h112 h116 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34677 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4778 u76 76),(R Z7351 u116 116),(R u1 Z14 1)⟩,⟨Z1126,(R Z5431 u96 96),Z1126,Z1126⟩,⟨(R u121 Z2112 121),(R (R Z5849 u48 48) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,(R Z6816 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4921,(R Z7520 u116 116),(R u71 Z363 71)⟩,⟨Z1378,Z5557,Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z6136,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R Z5037 u48 48) u112 112),(R Z7695 u116 116),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z1592,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1592,Z1592⟩,⟨Z2623,(R Z6444 u116 116),Z2623,Z2623⟩,⟨Z3663,(R Z7021 u99 99),Z3663,Z3663⟩⟩,⟨⟨Z943,Z5305,(R (R Z7835 u104 104) u116 116),Z943⟩,⟨(R (R Z1866 u99 99) u104 104),Z5748,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2832,Z6721,Z2832,Z2832⟩,⟨Z3861,(R (R Z7156 u99 99) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4812 u76 76),Z7430,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1193 20),Z5464,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2177,Z5972,Z2177,Z2177⟩,⟨(R u126 Z3206 126),(R Z6849 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u66 Z483 66),Z4954,(R Z7544 u116 116),(R u66 Z483 66)⟩,⟨(R u20 Z1402 20),Z5577,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u126 Z2382 126),Z6232,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,Z6938,Z3471,Z3471⟩⟩,⟨⟨Z686,(R (R Z5201 u48 48) u112 112),(R Z7736 u104 104),Z686⟩,⟨(R u1 Z1672 1),(R (R Z5656 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2672,Z6524,Z2672,Z2672⟩,⟨Z3713,Z7055,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z982 20),(R Z5346 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1911,Z5779,Z1911,Z1911⟩,⟨(R Z2874 u87 87),Z6744,(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨Z4211,Z7209,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z4836 u76 76) u96 96),(R Z7463 u104 104),(R Z268 u2 2)⟩,⟨(R u121 Z1274 121),(R (R Z5491 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,(R Z6024 u116 116),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6872 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z547,(R Z4983 u96 96),(R Z7586 u116 116),Z547⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5593 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2441,Z6304,Z2441,Z2441⟩,⟨Z3564,Z6961,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),(R Z5235 u96 96),(R Z7766 u116 116),(R u7 Z719 7)⟩,⟨(R u66 Z1757 66),(R (R Z5691 u48 48) u112 112),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2719,(R Z6596 u116 116),Z2719,Z2719⟩,⟨Z3763,Z7078,Z3763,Z3763⟩⟩,⟨⟨Z1044,Z5377,Z1044,Z1044⟩,⟨Z1957,(R (R Z5801 u48 48) u112 112),Z1957,Z1957⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6773,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4487 u48 48) u112 112),Z7262,(R (R Z4487 u48 48) u112 112),(R (R Z4487 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4870 u76 76),(R Z7496 u104 104),(R u7 Z317 7)⟩,⟨Z1338,(R Z5517 u96 96),Z1338,Z1338⟩,⟨Z2258,(R Z6076 u99 99),Z2258,Z2258⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨Z571,Z5006,(R Z7621 u116 116),Z571⟩,⟨(R u126 Z1533 126),(R Z5616 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2560,(R Z6374 u99 99),Z2560,Z2560⟩,⟨Z3613,(R Z6990 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z864,Z5273,(R (R Z7810 u104 104) u116 116),Z864⟩,⟨Z1825,Z5711,Z1825,Z1825⟩,⟨Z2771,(R Z6668 u116 116),Z2771,Z2771⟩,⟨Z3805,(R Z7123 u104 104),Z3805,Z3805⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5405,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5832,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4736 u76 76),Z7303,(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4791 u76 76),(R (R Z7390 u104 104) u116 116),(R (R u1 Z18 1) u2 2)⟩,⟨(R u7 Z1135 7),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6829,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4930 u48 48) u112 112),(R Z7526 u104 104),(R Z386 u104 104)⟩,⟨(R Z1389 u123 123),Z5561,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2326,Z6158,Z2326,Z2326⟩,⟨Z3430,(R Z6925 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z5041 u48 48) u112 112),(R Z7703 u116 116),Z657⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5640 u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2637,Z6464,Z2637,Z2637⟩,⟨Z3675,Z7026,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5314 u96 96),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5759,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2843,(R Z6729 u116 116),Z2843,Z2843⟩,⟨Z3868,(R Z7168 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4822 u76 76),Z7445,Z141⟩,⟨Z1224,Z5469,Z1224,Z1224⟩,⟨Z2186,Z5988,Z2186,Z2186⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6854 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4964,(R Z7555 u116 116),(R (R Z489 u73 73) u76 76)⟩,⟨Z1406,Z5581,Z1406,Z1406⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3512,Z6942,Z3512,Z3512⟩⟩,⟨⟨Z696,Z5207,Z7744,Z696⟩,⟨Z1726,Z5666,Z1726,Z1726⟩,⟨(R u20 Z2676 20),(R Z6542 u99 99),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3719,(R Z7061 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u20 Z986 20),Z5355,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5786,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2878,Z6751,Z2878,Z2878⟩,⟨Z4243,Z7217,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z4847 u76 76),(R Z7470 u99 99),(R u66 Z284 66)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5502,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6038,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6879 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z552,(R Z4987 u96 96),Z7591,Z552⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5597 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6316,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3570,(R Z6969 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R Z5241 u96 96),(R Z7774 u116 116),(R u7 Z725 7)⟩,⟨Z1779,Z5696,Z1779,Z1779⟩,⟨(R (R Z2743 u54 54) u61 61),Z6620,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3780,Z7084,Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R Z5383 u48 48) u112 112),(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨(R Z1973 u104 104),Z5812,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2941 57),Z6783,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4563 u48 48) u112 112),Z7271,(R (R Z4563 u48 48) u112 112),(R (R Z4563 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z4884 u48 48) u76 76) u112 112),Z7501,(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5525 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2276,(R Z6084 u104 104),Z2276,Z2276⟩,⟨Z3375,(R Z6899 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z609,Z5015,(R Z7632 u116 116),Z609⟩,⟨(R u126 Z1545 126),(R Z5622 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2584 u58 58),(R Z6382 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3620,(R Z6996 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z879 20),Z5282,(R Z7820 u99 99),(R u20 Z879 20)⟩,⟨Z1829,(R (R Z5725 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u126 Z2807 126),(R (R Z6684 u104 104) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,Z7134,Z3823,Z3823⟩⟩,⟨⟨Z1105,Z5413,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5836,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6803,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4740 u76 76),Z7314,(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4795 u76 76),Z7401,(R u66 (R u65 Z65 65) 66)⟩,⟨(R u7 Z1143 7),(R Z5440 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5860,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6834 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4945 u48 48) u112 112),Z7531,Z440⟩,⟨Z1394,Z5565,Z1394,Z1394⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨Z3441,Z6929,Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5045,(R Z7710 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,(R Z5645 u96 96),Z1614,Z1614⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6484,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3690,Z7038,Z3690,Z3690⟩⟩,⟨⟨(R u20 Z974 20),Z5323,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1888,(R (R Z5769 u48 48) u112 112),Z1888,Z1888⟩,⟨Z2854,Z6734,Z2854,Z2854⟩,⟨(R Z4007 u76 76),Z7192,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R Z4828 u76 76) u96 96),Z7449,(R u66 Z180 66)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5476,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2194,Z5998,Z2194,Z2194⟩,⟨(R u64 Z3221 64),Z6859,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z503,Z4971,(R Z7566 u116 116),Z503⟩,⟨(R u20 Z1411 20),Z5585,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2413,Z6260,Z2413,Z2413⟩,⟨Z3524,Z6948,Z3524,Z3524⟩⟩,⟨⟨Z702,Z5220,(R (R Z7749 u99 99) u104 104),Z702⟩,⟨Z1749,(R (R Z5680 u48 48) u112 112),Z1749,Z1749⟩,⟨Z2680,(R Z6552 u104 104),Z2680,Z2680⟩,⟨Z3738,Z7068,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z990 20),Z5361,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1928,Z5793,Z1928,Z1928⟩,⟨(R u64 Z2887 64),(R Z6757 u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z4399,(R Z7225 u116 116),Z4399,Z4399⟩⟩⟩,⟨⟨⟨Z288,(R Z4860 u76 76),(R (R Z7481 u104 104) u116 116),Z288⟩,⟨Z1316,(R Z5509 u96 96),Z1316,Z1316⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨Z3328,Z6886,Z3328,Z3328⟩⟩,⟨⟨Z559,Z4993,(R Z7595 u116 116),Z559⟩,⟨Z1484,(R Z5606 u96 96),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6340,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩,⟨⟨(R Z780 u48 48),(R Z5246 u96 96),(R Z7792 u116 116),(R Z780 u48 48)⟩,⟨Z1791,Z5701,Z1791,Z1791⟩,⟨Z2757,(R (R Z6634 u99 99) u104 104),Z2757,Z2757⟩,⟨Z3786,Z7096,Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z5392,(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨Z1977,(R (R Z5819 u48 48) u112 112),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6788 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4655 u48 48) u112 112),Z7293,(R (R Z4655 u48 48) u112 112),(R (R Z4655 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z4888 u48 48) u76 76) u112 112),Z7508,(R u7 Z339 7)⟩,⟨Z1365,(R (R Z5535 u48 48) u112 112),Z1365,Z1365⟩,⟨(R (R Z2291 u76 76) u112 112),Z6100,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3382,Z6905,Z3382,Z3382⟩⟩,⟨⟨Z623,Z5019,Z7646,Z623⟩,⟨Z1554,(R Z5626 u96 96),Z1554,Z1554⟩,⟨(R Z2607 u116 116),(R Z6394 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3641,Z7003,Z3641,Z3641⟩⟩,⟨⟨(R u66 Z909 66),Z5290,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u66 Z909 66)⟩,⟨Z1833,(R (R Z5733 u48 48) u112 112),Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R Z6712 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,(R Z7140 u104 104),Z3835,Z3835⟩⟩,⟨⟨Z1113,Z5420,Z1113,Z1113⟩,⟨(R Z2052 u48 48),(R (R Z5841 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4746 u76 76),Z7326,(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4800 u76 76) u96 96),Z7412,(R u66 (R u65 Z69 65) 66)⟩,⟨(R u7 Z1149 7),(R (R Z5447 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5872,Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z6843 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z456,Z4949,(R Z7537 u116 116),Z456⟩,⟨Z1398,(R (R Z5569 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2345,(R Z6208 u99 99),Z2345,Z2345⟩,⟨Z3454,Z6933,Z3454,Z3454⟩⟩,⟨⟨Z682,Z5054,(R (R Z7725 u104 104) u116 116),Z682⟩,⟨(R u64 Z1626 64),(R Z5649 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,⟨Z3707,(R Z7048 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z978 20),(R Z5340 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1897,(R (R Z5773 u48 48) u112 112),Z1897,Z1897⟩,⟨Z2862,Z6739,Z2862,Z2862⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7200 u116 116),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4832 u76 76) u96 96),Z7458,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),Z5487,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,(R Z6010 u104 104),Z2209,Z2209⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z6866 u99 99),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z4978,Z7579,(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5589 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2425 u48 48),Z6284,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3533,Z6955,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z710 7),Z5227,(R Z7754 u104 104),(R u7 Z710 7)⟩,⟨(R u66 Z1753 66),(R (R Z5687 u48 48) u112 112),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u20 Z2684 20),(R Z6576 u99 99),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3753,Z7073,Z3753,Z3753⟩⟩,⟨⟨(R u20 Z996 20),Z5373,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5797 u48 48) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2908,(R Z6762 u116 116),Z2908,Z2908⟩,⟨(R (R (R Z4441 u48 48) u96 96) u112 112),Z7248,(R (R (R Z4441 u48 48) u96 96) u112 112),(R (R (R Z4441 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z4864 u76 76),Z7492,(R u66 Z292 66)⟩,⟨Z1328,(R Z5513 u96 96),Z1328,Z1328⟩,⟨Z2251,Z6060,Z2251,Z2251⟩,⟨Z3341,Z6891,Z3341,Z3341⟩⟩,⟨⟨Z563,Z4997,(R Z7603 u116 116),Z563⟩,⟨Z1496,(R Z5611 u96 96),Z1496,Z1496⟩,⟨(R u121 Z2535 121),Z6362,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z6980 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5266,(R Z7800 u99 99),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1821,Z5705,Z1821,Z1821⟩,⟨Z2766,(R (R Z6648 u99 99) u116 116),Z2766,Z2766⟩,⟨Z3795,(R Z7105 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z1082,(R (R Z5400 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5826,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z6794,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4671 u48 48) u112 112),Z7298,(R (R Z4671 u48 48) u112 112),(R (R Z4671 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4896 u76 76),Z7514,(R u7 Z343 7)⟩,⟨Z1370,Z5549,Z1370,Z1370⟩,⟨Z2310,Z6118,Z2310,Z2310⟩,⟨Z3388,(R Z6912 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z5029 u48 48) u112 112),(R Z7676 u116 116),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z1568,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1568,Z1568⟩,⟨(R Z2612 u116 116),(R Z6424 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3647,(R Z7014 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5296 u48 48) u112 112),(R Z7831 u99 99),(R u20 Z919 20)⟩,⟨Z1837,(R (R Z5737 u48 48) u112 112),Z1837,Z1837⟩,⟨Z2825,Z6717,Z2825,Z2825⟩,⟨Z3841,Z7146,Z3841,Z3841⟩⟩,⟨⟨Z1121,(R (R Z5424 u48 48) u112 112),Z1121,Z1121⟩,⟨Z2083,(R (R Z5845 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z6811 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4750 u76 76),Z7335,(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4782 u76 76),Z7356,(R u1 Z15 1)⟩,⟨Z1127,(R Z5433 u96 96),Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R (R Z5850 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3088 64),Z6817,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4924 u96 96),Z7522,(R u71 Z365 71)⟩,⟨Z1379,Z5558,Z1379,Z1379⟩,⟨Z2322,Z6138,Z2322,Z2322⟩,⟨Z3424,Z6922,Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z5038 u48 48) u112 112),Z7697,Z652⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z5637 u48 48) u96 96) u112 112),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2632,Z6448,Z2632,Z2632⟩,⟨Z3665,Z7023,Z3665,Z3665⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z5308,(R (R Z7844 u104 104) u116 116),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5750,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2834,Z6723,Z2834,Z2834⟩,⟨Z3862,(R Z7158 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4813 u76 76) u96 96),Z7435,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1195 20),(R (R Z5466 u48 48) u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2180,Z5976,Z2180,Z2180⟩,⟨(R u126 Z3207 126),(R Z6851 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u66 Z484 66),(R (R Z4959 u48 48) u112 112),(R (R Z7547 u99 99) u104 104),(R u66 Z484 66)⟩,⟨(R u20 Z1403 20),Z5578,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2384 126),Z6236,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z6939 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z687,Z5204,(R Z7739 u116 116),Z687⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u20 Z2673 20),Z6532,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3715,Z7058,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z983 20),(R Z5348 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5780,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2875 u87 87),(R Z6746 u116 116),(R Z2875 u87 87),(R Z2875 u87 87)⟩,⟨(R (R Z4227 u48 48) u112 112),(R Z7213 u116 116),(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z4837 u76 76) u96 96),(R Z7466 u116 116),(R Z269 u2 2)⟩,⟨Z1288,(R (R Z5492 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2228,Z6028,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6874 u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z548,(R (R (R Z4984 u48 48) u96 96) u112 112),Z7588,Z548⟩,⟨Z1447,(R Z5594 u96 96),Z1447,Z1447⟩,⟨Z2444,Z6308,Z2444,Z2444⟩,⟨Z3566,Z6962,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),(R Z5237 u96 96),(R Z7768 u116 116),(R u7 Z720 7)⟩,⟨(R u66 Z1758 66),(R (R Z5692 u48 48) u112 112),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,⟨Z3775,(R Z7080 u116 116),Z3775,Z3775⟩⟩,⟨⟨Z1047,Z5378,Z1047,Z1047⟩,⟨Z1968,Z5805,Z1968,Z1968⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6779,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨Z4511,(R Z7263 u116 116),Z4511,Z4511⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4874 u76 76),Z7497,(R u71 Z322 71)⟩,⟨Z1339,(R Z5518 u96 96),Z1339,Z1339⟩,⟨Z2262,Z6078,Z2262,Z2262⟩,⟨Z3359,(R Z6896 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z572,Z5010,(R (R Z7625 u104 104) u116 116),Z572⟩,⟨(R u126 Z1535 126),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2576,(R Z6376 u99 99),Z2576,Z2576⟩,⟨Z3614,Z6992,Z3614,Z3614⟩⟩,⟨⟨Z873,Z5275,(R Z7813 u116 116),Z873⟩,⟨Z1826,Z5715,Z1826,Z1826⟩,⟨(R u126 Z2800 126),Z6672,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3806,(R Z7126 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5406,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5833,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6799 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4737 u76 76),(R Z7305 u116 116),(R Z4737 u76 76),(R Z4737 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R (R Z4792 u48 48) u76 76) u112 112),(R Z7393 u116 116),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u7 Z1137 7),(R Z5437 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6830,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4933,Z7527,(R u1 Z389 1)⟩,⟨(R Z1390 u123 123),Z5562,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2330,Z6168,Z2330,Z2330⟩,⟨Z3433,Z6926,Z3433,Z3433⟩⟩,⟨⟨Z663,Z5042,(R Z7705 u99 99),Z663⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5641 u96 96),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2652,(R Z6468 u99 99),Z2652,Z2652⟩,⟨Z3677,(R (R Z7029 u104 104) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z971 20),Z5315,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,(R (R Z5761 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2850,Z6731,Z2850,Z2850⟩,⟨Z3875,(R Z7170 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4824 u76 76),(R Z7446 u99 99),(R u20 Z158 20)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5472,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2187,Z5990,Z2187,Z2187⟩,⟨Z3211,(R Z6856 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z493,Z4965,(R (R Z7559 u104 104) u116 116),Z493⟩,⟨(R u20 Z1408 20),Z5582,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2396 u112 112),Z6248,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3515,(R Z6944 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z699,Z5208,Z7745,Z699⟩,⟨Z1729,Z5669,Z1729,Z1729⟩,⟨Z2677,(R Z6544 u99 99),Z2677,Z2677⟩,⟨Z3733,(R Z7063 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z987 20),(R (R Z5356 u48 48) u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5789 u48 48) u112 112),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2884,Z6753,Z2884,Z2884⟩,⟨(R (R Z4287 u48 48) u112 112),Z7218,(R (R Z4287 u48 48) u112 112),(R (R Z4287 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R Z4852 u48 48) u76 76) u112 112),(R (R Z7472 u99 99) u116 116),(R u66 Z285 66)⟩,⟨(R Z1312 u58 58),Z5504,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6040,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3317,(R Z6881 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z554,(R Z4989 u96 96),(R Z7592 u104 104),Z554⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6318,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3572,Z6970,Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z5242 u96 96),(R (R Z7777 u99 99) u104 104),Z758⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6622 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3782,Z7086,Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z5385,(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R Z1974 u104 104),Z5814,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2945 57),Z6784,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4595 u48 48) u112 112),(R Z7278 u104 104),(R (R Z4595 u48 48) u112 112),(R (R Z4595 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z4885 u48 48) u76 76) u112 112),Z7502,(R u7 Z336 7)⟩,⟨Z1362,Z5530,Z1362,Z1362⟩,⟨Z2282,Z6090,Z2282,Z2282⟩,⟨Z3376,Z6900,Z3376,Z3376⟩⟩,⟨⟨Z615,Z5016,Z7634,Z615⟩,⟨(R u126 Z1546 126),(R Z5623 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6384 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,Z6997,Z3632,Z3632⟩⟩,⟨⟨Z882,(R (R Z5285 u48 48) u112 112),(R Z7822 u99 99),Z882⟩,⟨Z1830,Z5727,Z1830,Z1830⟩,⟨(R u126 Z2809 126),(R Z6688 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3824,(R Z7135 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z1108,Z5414,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R (R Z5838 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4742 u76 76),(R Z7318 u116 116),(R Z4742 u76 76),(R Z4742 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4796 u76 76),Z7407,(R u66 (R u65 Z66 65) 66)⟩,⟨(R u7 Z1145 7),(R Z5441 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5863,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6835,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z444,Z4946,(R Z7532 u99 99),Z444⟩,⟨Z1395,(R (R Z5566 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3443,(R Z6930 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z679,Z5047,(R (R Z7713 u99 99) u104 104),Z679⟩,⟨(R u64 Z1615 64),(R Z5646 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6488 u116 116),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3691,Z7042,Z3691,Z3691⟩⟩,⟨⟨(R u20 Z975 20),(R Z5327 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1893,(R (R Z5770 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2856,Z6735,Z2856,Z2856⟩,⟨(R Z4019 u76 76),Z7193,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4829 u76 76) u96 96),(R Z7451 u116 116),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1235,Z5479,Z1235,Z1235⟩,⟨Z2196,(R Z6002 u99 99),Z2196,Z2196⟩,⟨Z3231,(R Z6861 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z514,(R (R Z4972 u48 48) u112 112),Z7568,Z514⟩,⟨(R u20 Z1412 20),Z5586,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2418,(R Z6268 u99 99),Z2418,Z2418⟩,⟨Z3527,Z6949,Z3527,Z3527⟩⟩,⟨⟨Z703,Z5221,(R Z7750 u99 99),Z703⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨(R u20 Z2681 20),Z6560,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3739,Z7069,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5366 u48 48) u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨Z2888,Z6758,Z2888,Z2888⟩,⟨Z4411,Z7239,Z4411,Z4411⟩⟩⟩,⟨⟨⟨Z289,(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z7484 u116 116),Z289⟩,⟨Z1317,(R Z5510 u96 96),Z1317,Z1317⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩,⟨⟨Z560,Z4994,Z7596,Z560⟩,⟨Z1487,(R Z5607 u96 96),Z1487,Z1487⟩,⟨(R u57 Z2512 57),Z6348,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z6975 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z5251 u48 48) u112 112),(R Z7794 u116 116),(R Z783 u48 48)⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨Z2758,(R (R Z6636 u99 99) u104 104),Z2758,Z2758⟩,⟨Z3787,Z7097,Z3787,Z3787⟩⟩,⟨⟨Z1076,(R (R Z5397 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5820 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6789,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4659 u48 48) u112 112),Z7294,(R (R Z4659 u48 48) u112 112),(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4889 u76 76),(R Z7510 u116 116),(R u7 Z340 7)⟩,⟨Z1366,Z5539,Z1366,Z1366⟩,⟨(R (R Z2293 u76 76) u112 112),Z6108,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3384,Z6908,Z3384,Z3384⟩⟩,⟨⟨Z624,(R (R Z5022 u48 48) u112 112),Z7649,Z624⟩,⟨Z1557,(R Z5627 u96 96),Z1557,Z1557⟩,⟨(R Z2608 u116 116),Z6404,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,(R Z7007 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u66 Z910 66),(R (R Z5292 u48 48) u112 112),(R (R Z7826 u99 99) u104 104),(R u66 Z910 66)⟩,⟨Z1834,(R (R Z5734 u48 48) u112 112),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z6713,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,Z7141,Z3837,Z3837⟩⟩,⟨⟨Z1114,Z5421,Z1114,Z1114⟩,⟨Z2053,(R (R Z5842 u48 48) u112 112),Z2053,Z2053⟩,⟨(R u57 Z3021 57),Z6808,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4747 u76 76),Z7332,(R Z4747 u76 76),(R Z4747 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R Z4806 u48 48) u76 76) u112 112),Z7413,(R u66 (R u65 Z70 65) 66)⟩,⟨Z1182,Z5453,Z1182,Z1182⟩,⟨Z2166,Z5956,Z2166,Z2166⟩,⟨(R u126 Z3199 126),Z6844,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z459,Z4950,(R Z7539 u99 99),Z459⟩,⟨(R u20 Z1399 20),(R (R Z5570 u48 48) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2346,Z6212,Z2346,Z2346⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z5195 u96 96),(R Z7728 u116 116),Z683⟩,⟨(R Z1627 u30 30),(R Z5650 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2669,(R Z6508 u99 99),Z2669,Z2669⟩,⟨Z3708,Z7049,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z979 20),(R Z5341 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1899,Z5774,Z1899,Z1899⟩,⟨Z2863,Z6740,Z2863,Z2863⟩,⟨Z4199,Z7202,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4833 u76 76) u96 96),(R Z7459 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5488 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z6012 u104 104),Z2212,Z2212⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z6867 u99 99) u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R Z4979 u96 96),(R Z7581 u99 99),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5590 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2426 u48 48),(R Z6288 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3534,(R Z6957 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5228 u48 48) u112 112),(R Z7757 u116 116),(R u7 Z713 7)⟩,⟨(R u66 Z1754 66),(R (R Z5688 u48 48) u112 112),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u20 Z2685 20),Z6580,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3754,Z7074,Z3754,Z3754⟩⟩,⟨⟨Z1023,Z5374,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5798 u48 48) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6764,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4443 u48 48) u96 96) u112 112),Z7251,(R (R (R Z4443 u48 48) u96 96) u112 112),(R (R (R Z4443 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z293,(R Z4865 u76 76),Z7493,Z293⟩,⟨Z1331,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1331,Z1331⟩,⟨Z2252,Z6062,Z2252,Z2252⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨Z564,Z4998,(R Z7610 u116 116),Z564⟩,⟨Z1497,(R Z5612 u96 96),Z1497,Z1497⟩,⟨(R u121 Z2538 121),Z6366,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,Z6983,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5270 u48 48) u112 112),(R (R Z7801 u99 99) u116 116),(R u1 Z814 1)⟩,⟨Z1822,Z5706,Z1822,Z1822⟩,⟨Z2767,(R Z6652 u99 99),Z2767,Z2767⟩,⟨Z3799,Z7107,Z3799,Z3799⟩⟩,⟨⟨Z1088,(R (R Z5401 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5828,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6795,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4683,Z7299,Z4683,Z4683⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4899 u76 76),(R Z7517 u104 104),(R u7 Z344 7)⟩,⟨Z1372,Z5550,Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z6124,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,Z6917,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z5032,(R Z7683 u116 116),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z1577,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1577,Z1577⟩,⟨Z2613,Z6428,Z2613,Z2613⟩,⟨Z3649,(R Z7016 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5297 u48 48) u112 112),(R (R Z7832 u99 99) u116 116),(R u20 Z922 20)⟩,⟨Z1838,Z5741,Z1838,Z1838⟩,⟨Z2826,Z6718,Z2826,Z2826⟩,⟨Z3854,(R Z7147 u104 104),Z3854,Z3854⟩⟩,⟨⟨Z1123,Z5426,Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R (R Z5846 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6812,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4768 u76 76),(R Z7336 u99 99),(R Z4768 u76 76),(R Z4768 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4786 u76 76) u96 96),(R Z7360 u116 116),(R u1 Z16 1)⟩,⟨Z1128,(R Z5434 u96 96),Z1128,Z1128⟩,⟨(R u121 Z2121 121),(R (R Z5851 u48 48) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3090 64),Z6823,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4926,(R Z7524 u99 99),(R u71 Z366 71)⟩,⟨Z1381,(R (R Z5559 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2323,(R Z6150 u104 104),Z2323,Z2323⟩,⟨Z3425,Z6923,Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R Z5039 u48 48) u112 112),(R Z7698 u99 99),Z653⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5638 u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2634,Z6452,Z2634,Z2634⟩,⟨Z3671,Z7024,Z3671,Z3671⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z5309,(R (R Z7846 u104 104) u116 116),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5751,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2836,Z6725,Z2836,Z2836⟩,⟨Z3864,(R Z7164 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4818 u76 76),(R Z7442 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1200 20),Z5467,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨(R u126 Z3208 126),Z6852,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z485,Z4960,(R (R Z7550 u99 99) u116 116),Z485⟩,⟨Z1404,Z5579,Z1404,Z1404⟩,⟨(R u126 Z2391 126),Z6238,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6940,Z3501,Z3501⟩⟩,⟨⟨Z689,Z5205,Z7742,Z689⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨Z2674,Z6536,Z2674,Z2674⟩,⟨Z3716,Z7059,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z984 20),(R Z5349 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5781,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2876 u87 87),Z6749,(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨Z4231,Z7215,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4841 u76 76),(R Z7468 u99 99),(R Z270 u2 2)⟩,⟨Z1302,(R (R Z5493 u48 48) u112 112),Z1302,Z1302⟩,⟨(R (R Z2236 u99 99) u123 123),Z6030,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6875 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z549,(R Z4985 u96 96),Z7589,Z549⟩,⟨Z1461,(R Z5595 u96 96),Z1461,Z1461⟩,⟨(R (R Z2449 u79 79) u112 112),Z6310,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3568,(R Z6964 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R Z5238 u96 96),(R Z7769 u99 99),(R u7 Z722 7)⟩,⟨(R Z1759 u97 97),Z5693,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6604 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3776,Z7082,Z3776,Z3776⟩⟩,⟨⟨Z1049,Z5379,Z1049,Z1049⟩,⟨(R Z1971 u104 104),Z5808,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2939 57),Z6780,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4539,Z7266,Z4539,Z4539⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7499 u116 116),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨Z1340,(R Z5519 u96 96),Z1340,Z1340⟩,⟨Z2270,Z6080,Z2270,Z2270⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩,⟨⟨Z599,Z5013,(R Z7626 u104 104),Z599⟩,⟨(R u126 Z1536 126),(R Z5620 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6378,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3616,Z6993,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z875 20),Z5277,(R Z7815 u116 116),(R u20 Z875 20)⟩,⟨Z1827,(R (R Z5718 u48 48) u112 112),Z1827,Z1827⟩,⟨(R u126 Z2803 126),(R Z6680 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3808,Z7128,Z3808,Z3808⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5407,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5834,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6801 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4738 u76 76) u96 96),Z7307,(R (R Z4738 u76 76) u96 96),(R (R Z4738 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4793 u76 76),Z7398,(R u66 (R u65 Z63 65) 66)⟩,⟨(R u7 Z1139 7),(R Z5438 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R (R Z3120 u123 123) u128 128),Z6831,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4935,(R Z7529 u116 116),(R u1 Z392 1)⟩,⟨(R Z1391 u123 123),Z5563,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2332,Z6172,Z2332,Z2332⟩,⟨Z3437,(R Z6927 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5043,Z7706,(R (R Z675 u30 30) u46 46)⟩,⟨Z1611,(R Z5643 u96 96),Z1611,Z1611⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6472,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3679,(R Z7032 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u20 Z972 20),Z5317,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1879,Z5766,Z1879,Z1879⟩,⟨Z2852,Z6732,Z2852,Z2852⟩,⟨Z3881,Z7189,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4825 u76 76),Z7447,(R u20 Z161 20)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5473,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2188,Z5992,Z2188,Z2188⟩,⟨(R u64 Z3219 64),Z6857,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z496,(R Z4966 u96 96),(R Z7562 u116 116),Z496⟩,⟨(R u20 Z1409 20),Z5583,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3519,Z6946,Z3519,Z3519⟩⟩,⟨⟨Z700,(R Z5209 u96 96),(R Z7746 u116 116),Z700⟩,⟨(R Z1734 u2 2),Z5670,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2678,Z6548,Z2678,Z2678⟩,⟨Z3735,Z7064,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z988 20),Z5357,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1924,Z5791,Z1924,Z1924⟩,⟨Z2885,Z6754,Z2885,Z2885⟩,⟨(R (R Z4343 u48 48) u112 112),Z7221,(R (R Z4343 u48 48) u112 112),(R (R Z4343 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z4853 u76 76),Z7475,(R u66 Z286 66)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5505,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6042,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z557,(R Z4990 u96 96),Z7593,Z557⟩,⟨Z1476,(R Z5602 u96 96),Z1476,Z1476⟩,⟨(R Z2453 u79 79),Z6328,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3574,Z6971,Z3574,Z3574⟩⟩,⟨⟨Z761,(R Z5243 u96 96),(R (R Z7780 u99 99) u116 116),Z761⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨Z2749,Z6628,Z2749,Z2749⟩,⟨Z3783,(R Z7090 u104 104),Z3783,Z3783⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5386,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1975,(R (R Z5817 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4623 u48 48) u112 112),(R (R Z7285 u104 104) u116 116),(R (R Z4623 u48 48) u112 112),(R (R Z4623 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z4886 u48 48) u76 76) u112 112),Z7503,(R u7 Z337 7)⟩,⟨Z1363,Z5531,Z1363,Z1363⟩,⟨(R Z2289 u112 112),Z6092,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩,⟨⟨Z620,Z5017,Z7639,Z620⟩,⟨(R Z1547 u96 96),(R Z5624 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6386,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3633,Z6998,Z3633,Z3633⟩⟩,⟨⟨(R u66 Z907 66),Z5287,(R (R Z7823 u99 99) u104 104),(R u66 Z907 66)⟩,⟨Z1831,Z5730,Z1831,Z1831⟩,⟨(R u126 Z2812 126),(R Z6704 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3830,Z7136,Z3830,Z3830⟩⟩,⟨⟨Z1109,Z5415,Z1109,Z1109⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5839 u48 48) u112 112),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6805,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4744 u48 48) u76 76) u112 112),Z7320,(R (R (R Z4744 u48 48) u76 76) u112 112),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4797 u76 76),(R Z7409 u116 116),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u7 Z1146 7),(R Z5442 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5864,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6837 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z452,Z4947,(R Z7534 u104 104),Z452⟩,⟨(R u20 Z1396 20),(R (R Z5567 u48 48) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2342,Z6194,Z2342,Z2342⟩,⟨Z3446,Z6931,Z3446,Z3446⟩⟩,⟨⟨Z680,Z5049,(R (R Z7716 u99 99) u116 116),Z680⟩,⟨(R u64 Z1616 64),(R Z5647 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6492,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3692,Z7043,Z3692,Z3692⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5333 u48 48) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1894,(R (R Z5771 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2857,Z6737,Z2857,Z2857⟩,⟨(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z7197 u104 104),(R (R (R Z4023 u48 48) u76 76) u112 112),(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4830 u76 76) u96 96),Z7453,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z5480,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z6004 u99 99),Z2204,Z2204⟩,⟨Z3257,(R (R Z6864 u99 99) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z515,Z4975,(R Z7576 u116 116),Z515⟩,⟨(R u20 Z1414 20),(R Z5587 u96 96),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2422 u48 48),Z6272,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3530,Z6950,Z3530,Z3530⟩⟩,⟨⟨Z704,(R Z5222 u96 96),(R (R Z7752 u99 99) u116 116),Z704⟩,⟨(R u66 Z1751 66),Z5684,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u20 Z2682 20),(R Z6562 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3741,Z7071,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z994 20),Z5367,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1937,Z5795,Z1937,Z1937⟩,⟨Z2897,(R Z6759 u104 104),Z2897,Z2897⟩,⟨(R Z4423 u96 96),Z7242,(R Z4423 u96 96),(R Z4423 u96 96)⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z4862 u76 76),Z7490,(R u66 Z290 66)⟩,⟨Z1325,(R Z5511 u96 96),Z1325,Z1325⟩,⟨Z2246,Z6052,Z2246,Z2246⟩,⟨Z3337,Z6888,Z3337,Z3337⟩⟩,⟨⟨Z561,(R (R Z4995 u48 48) u112 112),Z7597,Z561⟩,⟨Z1490,(R Z5608 u96 96),Z1490,Z1490⟩,⟨(R u57 Z2518 57),Z6354,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5260,(R (R Z7798 u99 99) u104 104),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1819,Z5703,Z1819,Z1819⟩,⟨Z2761,(R Z6644 u99 99),Z2761,Z2761⟩,⟨Z3789,Z7098,Z3789,Z3789⟩⟩,⟨⟨Z1077,(R (R Z5398 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R (R Z5821 u48 48) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R Z6791 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4663 u48 48) u112 112),Z7295,(R (R Z4663 u48 48) u112 112),(R (R Z4663 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4892 u76 76),Z7512,(R u7 Z341 7)⟩,⟨Z1368,Z5540,Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u112 112),Z6112,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩,⟨⟨Z625,Z5025,(R (R Z7671 u99 99) u116 116),Z625⟩,⟨Z1560,(R Z5630 u96 96),Z1560,Z1560⟩,⟨(R Z2610 u116 116),Z6408,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3644,(R Z7009 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R (R Z5294 u48 48) u112 112),(R (R Z7828 u99 99) u116 116),(R (R Z912 u81 81) u84 84)⟩,⟨Z1835,(R (R Z5735 u48 48) u112 112),Z1835,Z1835⟩,⟨(R u126 Z2818 126),Z6715,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3839,Z7142,Z3839,Z3839⟩⟩,⟨⟨Z1118,Z5422,Z1118,Z1118⟩,⟨(R Z2054 u48 48),(R (R Z5843 u48 48) u112 112),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3022 57),Z6809,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4748 u76 76),Z7333,(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4810 u76 76),Z7414,(R u66 (R u65 Z71 65) 66)⟩,⟨(R u20 Z1183 20),(R (R Z5457 u48 48) u112 112),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2173,Z5964,Z2173,Z2173⟩,⟨(R u126 Z3204 126),(R Z6846 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u2 2),Z4952,Z7540,(R Z461 u2 2)⟩,⟨Z1400,(R (R Z5571 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2347,Z6224,Z2347,Z2347⟩,⟨Z3458,Z6936,Z3458,Z3458⟩⟩,⟨⟨Z684,Z5198,Z7733,Z684⟩,⟨(R u1 Z1663 1),(R Z5651 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2670 20),Z6512,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3710,(R Z7051 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z980 20),(R Z5344 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1900,Z5775,Z1900,Z1900⟩,⟨Z2865,(R Z6741 u99 99),Z2865,Z2865⟩,⟨(R Z4203 u96 96),Z7204,(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4834 u76 76) u96 96),(R Z7461 u99 99),Z247⟩,⟨(R u121 Z1265 121),(R (R Z5489 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,Z6020,Z2216,Z2216⟩,⟨(R Z3261 u128 128),(R Z6868 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z4981 u96 96),(R Z7583 u104 104),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2438,Z6292,Z2438,Z2438⟩,⟨Z3550,Z6959,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),Z5233,(R Z7759 u104 104),(R u7 Z714 7)⟩,⟨Z1755,(R (R Z5689 u48 48) u112 112),Z1755,Z1755⟩,⟨(R u20 Z2686 20),(R Z6584 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3756,(R Z7075 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z1032,(R (R Z5375 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1955,(R (R Z5799 u48 48) u112 112),Z1955,Z1955⟩,⟨(R (R Z2926 u116 116) u128 128),Z6765,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4455 u96 96),Z7257,(R Z4455 u96 96),(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4866 u76 76),(R Z7494 u99 99),(R Z297 u69 69)⟩,⟨Z1336,(R Z5515 u96 96),Z1336,Z1336⟩,⟨Z2256,Z6068,Z2256,Z2256⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨Z569,Z5000,(R (R Z7613 u99 99) u104 104),Z569⟩,⟨Z1498,(R Z5613 u96 96),Z1498,Z1498⟩,⟨(R u121 Z2544 121),Z6368,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3608,Z6986,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),Z5271,(R Z7808 u104 104),(R u1 Z817 1)⟩,⟨Z1823,Z5707,Z1823,Z1823⟩,⟨Z2769,(R Z6656 u104 104),Z2769,Z2769⟩,⟨Z3801,Z7108,Z3801,Z3801⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z5402 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),Z5829,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6796,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4711,(R Z7300 u99 99),Z4711,Z4711⟩⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4900 u76 76),Z7518,(R u71 Z361 71)⟩,⟨Z1373,Z5551,Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6130,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z6918,Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5034,Z7688,(R (R Z649 u69 69) u79 79)⟩,⟨Z1578,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1578,Z1578⟩,⟨Z2619,(R Z6432 u104 104),Z2619,Z2619⟩,⟨Z3651,(R (R Z7017 u99 99) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z924 20),Z5301,(R Z7833 u104 104),(R u20 Z924 20)⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨Z2827,Z6719,Z2827,Z2827⟩,⟨Z3858,(R Z7150 u116 116),Z3858,Z3858⟩⟩,⟨⟨Z1124,Z5427,Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R (R Z5847 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6813 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4774 u76 76),Z7337,(R Z4774 u76 76),(R Z4774 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4787 u76 76),Z7367,(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R Z5435 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z5852 u48 48) u112 112),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3095 u58 58),(R Z6827 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z4927,Z7525,(R u71 Z368 71)⟩,⟨Z1384,Z5560,Z1384,Z1384⟩,⟨Z2325,(R Z6152 u104 104),Z2325,Z2325⟩,⟨Z3427,Z6924,Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R Z5040 u48 48) u112 112),(R Z7700 u104 104),Z654⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5639 u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2635,Z6460,Z2635,Z2635⟩,⟨Z3674,(R Z7025 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5310,(R (R Z7848 u104 104) u116 116),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R Z5754 u48 48) u112 112),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2838,(R Z6726 u104 104),Z2838,Z2838⟩,⟨Z3866,(R (R Z7165 u104 104) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4819 u48 48) u76 76) u112 112),Z7444,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,Z5468,Z1206,Z1206⟩,⟨Z2185,Z5984,Z2185,Z2185⟩,⟨(R u126 Z3209 126),Z6853,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u66 Z486 66),Z4962,Z7554,(R u66 Z486 66)⟩,⟨(R u20 Z1405 20),Z5580,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,(R Z6941 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z691,Z5206,(R Z7743 u104 104),Z691⟩,⟨Z1724,(R (R Z5665 u48 48) u112 112),Z1724,Z1724⟩,⟨(R u20 Z2675 20),Z6538,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3718,Z7060,Z3718,Z3718⟩⟩,⟨⟨(R u20 Z985 20),Z5353,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1921 u69 69),Z5784,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2877 u87 87),Z6750,(R Z2877 u87 87),(R Z2877 u87 87)⟩,⟨Z4239,Z7216,Z4239,Z4239⟩⟩⟩,⟨⟨⟨Z271,(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z7469 u99 99) u104 104),Z271⟩,⟨(R (R Z1310 u30 30) u58 58),Z5501,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2238 u123 123),Z6032,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6876 u104 104) u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z551,(R Z4986 u96 96),(R Z7590 u99 99),Z551⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5596 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6312,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3569,Z6965,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5240 u48 48) u96 96) u112 112),(R Z7771 u104 104),(R u7 Z723 7)⟩,⟨Z1773,Z5695,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6610 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3778,Z7083,Z3778,Z3778⟩⟩,⟨⟨Z1058,Z5380,Z1058,Z1058⟩,⟨(R Z1972 u104 104),Z5809,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2940 57),Z6782,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4543,(R Z7267 u104 104),Z4543,Z4543⟩⟩⟩,⟨⟨⟨Z334,(R (R (R Z4883 u48 48) u76 76) u112 112),Z7500,Z334⟩,⟨Z1341,(R Z5520 u96 96),Z1341,Z1341⟩,⟨Z2271,(R Z6082 u104 104),Z2271,Z2271⟩,⟨Z3373,Z6898,Z3373,Z3373⟩⟩,⟨⟨Z602,(R (R Z5014 u48 48) u112 112),(R Z7628 u116 116),Z602⟩,⟨(R u126 Z1544 126),(R Z5621 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6380,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3619,Z6995,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5278 u48 48) u112 112),(R (R Z7818 u99 99) u104 104),(R u20 Z877 20)⟩,⟨Z1828,Z5722,Z1828,Z1828⟩,⟨(R u126 Z2806 126),(R (R Z6682 u104 104) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3809,Z7133,Z3809,Z3809⟩⟩,⟨⟨Z1103,Z5408,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6802,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨(R Z4739 u76 76),Z7310,(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4794 u76 76),Z7400,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u7 Z1141 7),(R Z5439 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5858,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6832 u99 99),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4944,Z7530,(R u1 Z398 1)⟩,⟨(R Z1393 u123 123),Z5564,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2334,Z6176,Z2334,Z2334⟩,⟨Z3439,Z6928,Z3439,Z3439⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5044,(R Z7707 u104 104),(R (R Z676 u30 30) u46 46)⟩,⟨Z1612,(R Z5644 u96 96),Z1612,Z1612⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6476 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3689,(R Z7036 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5320 u48 48) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1885,(R (R Z5768 u48 48) u112 112),Z1885,Z1885⟩,⟨Z2853,Z6733,Z2853,Z2853⟩,⟨(R Z3983 u76 76),Z7191,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z4826 u76 76) u96 96),(R Z7448 u104 104),(R Z163 u2 2)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5474 u48 48) u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u64 Z3220 64),(R Z6858 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z499,Z4968,(R Z7564 u116 116),Z499⟩,⟨Z1410,Z5584,Z1410,Z1410⟩,⟨Z2412,Z6256,Z2412,Z2412⟩,⟨Z3521,Z6947,Z3521,Z3521⟩⟩,⟨⟨Z701,Z5212,Z7747,Z701⟩,⟨(R Z1735 u2 2),(R (R Z5673 u48 48) u112 112),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u20 Z2679 20),(R Z6550 u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3737,(R Z7066 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z989 20),Z5359,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,Z5792,Z1925,Z1925⟩,⟨(R u64 Z2886 64),Z6756,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨(R (R Z4393 u48 48) u112 112),(R Z7222 u104 104),(R (R Z4393 u48 48) u112 112),(R (R Z4393 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨Z287,(R Z4857 u76 76),(R Z7477 u116 116),Z287⟩,⟨(R (R Z1314 u30 30) u58 58),Z5508,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,⟨Z3326,Z6884,Z3326,Z3326⟩⟩,⟨⟨Z558,Z4991,Z7594,Z558⟩,⟨Z1479,(R Z5605 u96 96),Z1479,Z1479⟩,⟨Z2507,(R Z6332 u104 104),Z2507,Z2507⟩,⟨Z3579,Z6972,Z3579,Z3579⟩⟩,⟨⟨Z770,(R Z5245 u96 96),(R (R Z7789 u104 104) u116 116),Z770⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨Z2755,(R Z6632 u99 99),Z2755,Z2755⟩,⟨Z3784,(R Z7093 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R (R Z5390 u48 48) u112 112),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z1976 u104 104),(R (R Z5818 u48 48) u112 112),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2947 57),(R Z6786 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4651 u48 48) u112 112),(R Z7290 u116 116),(R (R Z4651 u48 48) u112 112),(R (R Z4651 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z4887 u48 48) u76 76) u112 112),Z7506,(R u7 Z338 7)⟩,⟨Z1364,Z5534,Z1364,Z1364⟩,⟨(R (R Z2290 u76 76) u112 112),Z6098,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3380,Z6904,Z3380,Z3380⟩⟩,⟨⟨Z621,Z5018,(R Z7641 u116 116),Z621⟩,⟨Z1553,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1553,Z1553⟩,⟨Z2596,Z6390,Z2596,Z2596⟩,⟨Z3635,(R Z6999 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z908,Z5288,(R (R Z7824 u99 99) u104 104),Z908⟩,⟨Z1832,(R (R Z5732 u48 48) u112 112),Z1832,Z1832⟩,⟨(R u126 Z2813 126),Z6708,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,Z7137,Z3833,Z3833⟩⟩,⟨⟨Z1112,Z5419,Z1112,Z1112⟩,⟨Z2042,(R (R Z5840 u48 48) u112 112),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6806,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4745 u76 76),Z7322,(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4799 u76 76),Z7411,(R u66 (R u65 Z68 65) 66)⟩,⟨(R u7 Z1148 7),Z5444,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2163,Z5866,Z2163,Z2163⟩,⟨(R u126 Z3197 126),(R Z6841 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,Z4948,Z7536,Z453⟩,⟨Z1397,(R (R Z5568 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2344,Z6200,Z2344,Z2344⟩,⟨Z3451,Z6932,Z3451,Z3451⟩⟩,⟨⟨Z681,Z5052,(R Z7721 u116 116),Z681⟩,⟨Z1623,(R Z5648 u96 96),Z1623,Z1623⟩,⟨Z2667,Z6494,Z2667,Z2667⟩,⟨Z3696,Z7044,Z3696,Z3696⟩⟩,⟨⟨(R u20 Z977 20),Z5336,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1895,(R (R Z5772 u48 48) u112 112),Z1895,Z1895⟩,⟨Z2859,Z6738,Z2859,Z2859⟩,⟨(R Z4035 u76 76),Z7198,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),Z7457,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5481 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6008,Z2207,Z2207⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6865 u99 99),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z519,Z4977,Z7578,Z519⟩,⟨Z1424,(R Z5588 u96 96),Z1424,Z1424⟩,⟨(R Z2423 u48 48),(R Z6276 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3531,Z6953,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),Z5224,(R Z7753 u99 99),(R u7 Z707 7)⟩,⟨Z1752,Z5685,Z1752,Z1752⟩,⟨Z2683,Z6572,Z2683,Z2683⟩,⟨Z3750,Z7072,Z3750,Z3750⟩⟩,⟨⟨(R u20 Z995 20),Z5371,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5796 u48 48) u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z6760,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R Z4427 u96 96),(R Z7246 u116 116),(R Z4427 u96 96),(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z4863 u76 76),Z7491,(R u66 Z291 66)⟩,⟨Z1326,(R Z5512 u96 96),Z1326,Z1326⟩,⟨Z2250,Z6056,Z2250,Z2250⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨Z562,Z4996,(R Z7600 u104 104),Z562⟩,⟨Z1495,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1495,Z1495⟩,⟨(R u57 Z2522 57),Z6356,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3594,Z6978,Z3594,Z3594⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R Z5261 u48 48) u112 112),(R Z7799 u99 99),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1820,Z5704,Z1820,Z1820⟩,⟨Z2764,(R (R Z6646 u99 99) u116 116),Z2764,Z2764⟩,⟨Z3792,(R Z7102 u104 104),Z3792,Z3792⟩⟩,⟨⟨Z1079,(R (R Z5399 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R (R Z5822 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6793,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4667 u48 48) u112 112),Z7297,(R (R Z4667 u48 48) u112 112),(R (R Z4667 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4893 u76 76),Z7513,(R u7 Z342 7)⟩,⟨Z1369,(R (R Z5544 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3386,Z6911,Z3386,Z3386⟩⟩,⟨⟨Z635,Z5027,Z7674,Z635⟩,⟨Z1566,(R Z5631 u96 96),Z1566,Z1566⟩,⟨Z2611,Z6416,Z2611,Z2611⟩,⟨Z3645,(R Z7011 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z917,(R (R Z5295 u48 48) u112 112),(R (R Z7830 u99 99) u116 116),Z917⟩,⟨Z1836,(R (R Z5736 u48 48) u112 112),Z1836,Z1836⟩,⟨Z2821,Z6716,Z2821,Z2821⟩,⟨Z3840,(R Z7143 u116 116),Z3840,Z3840⟩⟩,⟨⟨Z1119,Z5423,Z1119,Z1119⟩,⟨(R Z2055 u48 48),(R (R Z5844 u48 48) u112 112),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3030 57),Z6810,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4749 u76 76),Z7334,(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4811 u76 76),(R Z7421 u116 116),(R u66 Z87 66)⟩,⟨(R u20 Z1189 20),Z5462,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2175,Z5968,Z2175,Z2175⟩,⟨(R u126 Z3205 126),Z6848,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u2 2),(R Z4953 u96 96),(R Z7541 u104 104),(R Z462 u2 2)⟩,⟨Z1401,Z5575,Z1401,Z1401⟩,⟨(R u126 Z2380 126),(R Z6228 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩,⟨⟨Z685,Z5200,(R Z7734 u99 99),Z685⟩,⟨(R u1 Z1666 1),(R Z5652 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,(R Z6516 u104 104),Z2671,Z2671⟩,⟨Z3712,Z7054,Z3712,Z3712⟩⟩,⟨⟨(R u20 Z981 20),(R (R (R Z5345 u48 48) u96 96) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1905,Z5777,Z1905,Z1905⟩,⟨(R Z2873 u87 87),(R Z6743 u104 104),(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨Z4207,Z7206,Z4207,Z4207⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4835 u76 76) u96 96),Z7462,Z267⟩,⟨(R u121 Z1268 121),(R (R Z5490 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z6022 u116 116),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6869 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4982 u96 96),Z7584,(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5592 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2439,Z6294,Z2439,Z2439⟩,⟨Z3563,Z6960,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),Z5234,(R (R Z7761 u104 104) u116 116),(R u7 Z716 7)⟩,⟨(R u66 Z1756 66),(R (R Z5690 u48 48) u112 112),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2687,Z6592,Z2687,Z2687⟩,⟨Z3757,(R Z7077 u104 104),Z3757,Z3757⟩⟩,⟨⟨Z1038,Z5376,Z1038,Z1038⟩,⟨Z1956,(R (R Z5800 u48 48) u112 112),Z1956,Z1956⟩,⟨(R (R Z2928 u104 104) u128 128),Z6767,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4459 u96 96),(R Z7260 u104 104),(R Z4459 u96 96),(R Z4459 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z4869 u48 48) u76 76) u112 112),Z7495,(R u7 Z315 7)⟩,⟨Z1337,(R Z5516 u96 96),Z1337,Z1337⟩,⟨Z2257,Z6070,Z2257,Z2257⟩,⟨Z3353,(R Z6894 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z570,(R (R Z5005 u48 48) u112 112),(R (R Z7616 u99 99) u116 116),Z570⟩,⟨Z1499,(R Z5615 u96 96),Z1499,Z1499⟩,⟨(R (R Z2556 u81 81) u97 97),Z6370,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3610,Z6988,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),Z5272,(R Z7809 u104 104),(R u1 Z823 1)⟩,⟨Z1824,(R (R Z5710 u48 48) u112 112),Z1824,Z1824⟩,⟨Z2770,Z6664,Z2770,Z2770⟩,⟨Z3803,Z7119,Z3803,Z3803⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5404,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5831,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6797,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4734 u76 76),(R Z7302 u104 104),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4901 u76 76),Z7519,(R u71 Z362 71)⟩,⟨Z1375,(R (R Z5552 u48 48) u112 112),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z6134,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z6919,Z3415,Z3415⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z5036 u48 48) u112 112),Z7693,(R (R Z650 u69 69) u73 73)⟩,⟨Z1579,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1579,Z1579⟩,⟨Z2620,Z6440,Z2620,Z2620⟩,⟨Z3661,(R (R Z7020 u99 99) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z926 20),Z5302,(R Z7834 u104 104),(R u20 Z926 20)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5745,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2830,Z6720,Z2830,Z2830⟩,⟨Z3859,(R (R Z7153 u99 99) u104 104),Z3859,Z3859⟩⟩,⟨⟨Z1125,Z5429,Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R (R Z5848 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6814,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4777 u48 48) u76 76) u112 112),Z7342,(R (R (R Z4777 u48 48) u76 76) u112 112),(R (R (R Z4777 u48 48) u76 76) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34677 ok34677)
