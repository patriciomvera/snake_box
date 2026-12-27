import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s33055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117657073008668) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 954863182198292534) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 1044917586049024008) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 127554355396644) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352267) (lf 1008923973335646294) (lf 352267) (lf 352267)) (node (lf 3691405331) (lf 1144026463994478650) (lf 3691405331) (lf 3691405331)) (node (lf 1108003719927611542) (lf 792716007184711692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708339384) (lf 936856486981271620) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161207443) (lf 1053925882802421784) (lf 14161207443) (lf 14161207443)) (node (lf 21475344416) (lf 9150621000632472748108) (lf 21475344416) (lf 21475344416)) (node (lf 140202699579551) (lf 127555161194516) (lf 140202699579551) (lf 140202699579551)) (lf 3522857)) (node (node (lf 85232590831888008332066826) (lf 117653516009500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1044949476048404616) (lf 9150666042126304673878) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 135805324288199) (lf 828752501724708890) (lf 135805324288199) (lf 135805324288199)) (lf 3441003))) (node (node (node (lf 1204359) (lf 981884783385329718) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 9150503894947532996662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079633) (lf 7010510420318724866056) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 999900283486847014) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 385041) (lf 1035951068658057312) (lf 385041) (lf 385041)) (node (lf 101167016476820) (lf 1117010363385823290) (lf 101167016476820) (lf 101167016476820)) (node (lf 12691900407449987498008) (lf 828753600296828940) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3318163) (lf 8191291221909447508030) (lf 3318163) (lf 3318163))) (node (node (lf 954846693886673028) (lf 8634031073187070640152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161633475) (lf 8486484175180238897236) (lf 14161633475) (lf 14161633475)) (node (lf 15101313232) (lf 6051252714582900473878) (lf 15101313232) (lf 15101313232)) (lf 3375425)) (node (node (lf 2214846491) (lf 1080976068271767580) (lf 2214846491) (lf 2214846491)) (node (lf 129206509461699) (lf 9150621008329054142554) (lf 129206509461699) (lf 129206509461699)) (node (lf 136904835916005) (lf 7674593220167616217120) (lf 136904835916005) (lf 136904835916005)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 125353386082362) (lf 4630618117) (lf 4630618117)) (node (lf 128654538793098) (lf 9150548930943806783542) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 127555698245674) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433759) (lf 819738698689249304) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 1117021358502264890) (lf 105015642742935) (lf 105015642742935)) (node (lf 745557) (lf 1044939576550342668) (lf 745557) (lf 745557)) (node (lf 3326221) (lf 999913472794493008) (lf 3326221) (lf 3326221))) (node (node (lf 7896026205551489900678) (lf 8412724187497681911832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13758931077) (lf 8634112170965712289876) (lf 13758931077) (lf 13758931077)) (node (lf 15504007331) (lf 8191102048734865047574) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 14966579355) (lf 1053959967663112220) (lf 14966579355) (lf 14966579355)) (node (lf 5436448781) (lf 9150639028225121796196) (lf 5436448781) (lf 5436448781)) (node (lf 131407411962027) (lf 127555698163744) (lf 131407411962027) (lf 131407411962027)) (lf 116557292929035))) (node (node (node (lf 319495) (lf 1144026464867303500) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 9371972910223507357750) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 5903624713299868942348) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 108863463030854) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456905) (lf 7896026202248525037592) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629402) (lf 9150548943038434689100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105784551419033653416149022) (lf 1044919785877618708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293463)) (node (node (lf 88520954929289) (lf 9150666008041444212760) (lf 88520954929289) (lf 88520954929289)) (node (lf 15503777987) (lf 9371927891819419615318) (lf 15503777987) (lf 15503777987)) (node (lf 125909249589412) (lf 8191210135125922136086) (lf 125909249589412) (lf 125909249589412)) (lf 3162463)) (node (node (lf 123156108132504) (lf 1144037459110920220) (lf 123156108132504) (lf 123156108132504)) (node (lf 5302214727) (lf 5903624711100845686792) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 828753601907441700) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1053925884748972056)))) (node (node (node (node (lf 155659) (lf 126450682527755) (lf 155659) (lf 155659)) (node (lf 827429) (lf 1026920777309962294) (lf 827429) (lf 827429)) (node (lf 12396716473473078771728) (lf 828750301493461000) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 855780697364217894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1400971) (lf 1080981567642140758) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1026937269984591930) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 828747003226963980) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 127556906319946) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46731190542357) (lf 8043699234030272217112) (lf 46731190542357) (lf 46731190542357)) (node (lf 2621472) (lf 9372026965513663807564) (lf 2621472) (lf 2621472)) (node (lf 9371954918371161129118) (lf 855765298966937620) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391789)) (node (node (lf 981871590588432522) (lf 126450682773532) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663051) (lf 8486511200076538052698) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 855785094605422618) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 1335435) (lf 1026920779659116598) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8265096208204882935862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8855446076609906966672) (lf 792727002032717832) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507124760752) (lf 8191210143922015158310) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 81605370723245044590002182) (lf 1117015862219309152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 1117012562409111610) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107521051) (lf 7453250294686092181516) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 1044957172092092478) (lf 3482023) (lf 3482023))) (node (node (lf 84023517438318590189256710) (lf 8043744270026546003992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042086981) (lf 9371927890719907987540) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101198496) (lf 7010483406417541988374) (lf 15101198496) (lf 15101198496)) (lf 3522881)) (node (node (lf 2080595991) (lf 981901273039798300) (lf 2080595991) (lf 2080595991)) (node (lf 8634004080183119200394) (lf 9372026973210245202010) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016103) (lf 101166882226208) (lf 16712016103) (lf 16712016103)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 136348502523962) (lf 10000343173) (lf 10000343173)) (node (lf 20133003300) (lf 8486484158687564480566) (lf 20133003300) (lf 20133003300)) (node (lf 5704933445) (lf 7231979435594699227144) (lf 5704933445) (lf 5704933445)) (node (lf 8121147479) (lf 111063023878218) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 963853888912588824) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 8043735291414593568844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794701) (lf 1071984264059142156) (lf 794701) (lf 794701)) (node (lf 3260687) (lf 1071984269562069086) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 9150593950447406153752) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377247941) (lf 8855491114249139077204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 855780696290476054) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 1318945) (lf 1008926169741606940) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 9150639029324633423974) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857656139946) (lf 1044939577892519968) (lf 130857656139946) (lf 130857656139946)) (lf 83571943882776))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 9371981917422762115126) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 792714907673067532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 127556906254410) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 8486322012608304431128) (lf 14027202705) (lf 14027202705)) (node (lf 4228341807) (lf 8634058123372137234508) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195727) (lf 7674566191972782178324) (lf 123710025195727) (lf 123710025195727)) (lf 3244315)) (node (node (lf 101715631349909) (lf 954863182198259740) (lf 101715631349909) (lf 101715631349909)) (node (lf 14027382981) (lf 8855446079352376918102) (lf 14027382981) (lf 14027382981)) (node (lf 65428391780423) (lf 8191291199919214952470) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)) (node (node (lf 1335331) (lf 1144039658134208540) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 7231790284410349322248) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 855780697230000164) (lf 132507192090831) (lf 132507192090831)) (lf 1116976279532273688)))) (node (node (node (node (lf 548883) (lf 139647037456412) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1116992771199549494) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 720650713075810312) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 127555161341990) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 1144031961552699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416606357) (lf 1117009263874179130) (lf 12416606357) (lf 12416606357)) (node (lf 66526426882073) (lf 1044919785340747788) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203773386943) (lf 127558248497246) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182981046451145187332) (lf 8633995044390051610648) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 6644359235) (lf 8412679184486756958292) (lf 6644359235) (lf 6644359235)) (node (lf 6510338137) (lf 7674755343157132083220) (lf 6510338137) (lf 6510338137)) (lf 3408183)) (node (node (lf 18143888236565) (lf 139646432919580) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 9371954915616207143002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 792723705108398112) (lf 135805189808295) (lf 135805189808295)) (lf 3457393))) (node (node (node (lf 1597603) (lf 1116992772475125814) (lf 1597603) (lf 1597603)) (node (lf 162730271342600) (lf 8855392018564662329398) (lf 162730271342600) (lf 162730271342600)) (node (lf 6107619411) (lf 891809492369981448) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 999890383050309670) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1080990363466727526) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 1080987063388209210) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 96766419206156) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 8191291226307494019142) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 8634040080386325397528) (lf 100615582834835) (lf 100615582834835)) (node (lf 11953940565910645915652) (lf 8855446078252865290324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778806307) (lf 1044923084546768918) (lf 6778806307) (lf 6778806307)) (lf 3227973)) (node (node (lf 6375596055) (lf 1053958868151468060) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 9150621011627589025888) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 999895885037682720) (lf 16712081641) (lf 16712081641)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 954875280517398604) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 8412724203990356328502) (lf 3154468903) (lf 3154468903)) (node (lf 5704818709) (lf 8191210127429340741640) (lf 5704818709) (lf 5704818709)) (node (lf 8523800631) (lf 882809992380973118) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731785) (lf 1035911484024258584) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 8634031101774372962380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 7010438369321756573716) (lf 630813) (lf 630813)) (lf 3195157)) (node (node (lf 48929945346057) (lf 9150611964845915668504) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 195719848296484) (lf 127555161210902) (lf 195719848296484) (lf 195719848296484)) (lf 3260753)) (node (node (lf 6509830173) (lf 1080983764853276700) (lf 6509830173) (lf 6509830173)) (node (lf 114362968260748) (lf 9372063008604333998182) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856929895) (lf 7674737335355692335136) (lf 62129856929895) (lf 62129856929895)) (lf 954846692946640920))) (node (node (node (lf 1677860873) (lf 1035944469373550603) (lf 1677860873) (lf 1677860873)) (node (lf 11879694480) (lf 9372026953419035902006) (lf 11879694480) (lf 11879694480)) (node (lf 118211661586583) (lf 7305577262904345001996) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161176) (lf 15570698328) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 9371765728147973521432) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 8412724216084984234060) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 792723704303091732) (lf 140202833862871) (lf 140202833862871)) (lf 3277089)) (node (node (lf 828750302635278484) (lf 1026920777309929500) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14027382921) (lf 8855464093750886432854) (lf 14027382921) (lf 14027382921)) (node (lf 13208400238163494748198) (lf 1044957169407737878) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381)) (node (node (lf 11208532131) (lf 1144040757645852700) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 6051207670890045292552) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058031) (lf 936845490522816548) (lf 132507192058031) (lf 132507192058031)) (lf 100064618266652)))) (node (node (node (node (lf 1138821) (lf 918834388602028086) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8265060179407863906358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432081) (lf 738665111585325064) (lf 14027432081) (lf 14027432081)) (node (lf 24696987728) (lf 891813892429758502) (lf 24696987728) (lf 24696987728))) (node (node (lf 112159850864778) (lf 1117012563684425818) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515685) (lf 1026938369496236090) (lf 1515685) (lf 1515685)) (node (lf 66526963769369) (lf 7305631306099873546252) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203706269886) (lf 891817185730150462) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10268876933) (lf 8043735262827291246616) (lf 10268876933) (lf 10268876933)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 8781587009179482718228) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 18143888187405) (lf 1008918473160097820) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509478091) (lf 9150612001129799385178) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076843046387410583718) (lf 1044925284241145888) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627))) (node (node (node (lf 1409359877) (lf 117656804573242) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 8265105215404137693238) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 999895883427069960) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 855780697632653354) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 1117021359777448042) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1117018059967332410) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 909828289194442764) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178765) (lf 1071984267951456326) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 8265123213309972791320) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289283) (lf 8634103163766457532500) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 792724803948953622) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 12819112095) (lf 981902372551442460) (lf 12819112095) (lf 12819112095)) (node (lf 42336231399437) (lf 9372026976508780085344) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 891813892027105312) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 1035940071326973963) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 999873890375893000) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114800375) (lf 127556100948030) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 1143997876691763224) (lf 10805715085) (lf 10805715085)) (node (lf 16711622809) (lf 8043744298613848326220) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 828747003763834900) (lf 69825498701911) (lf 69825498701911)) (lf 3162391)) (node (node (lf 48930482233353) (lf 9150620972045170425880) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736550504384708614) (lf 8486484176279750525014) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108474179749) (lf 999900282413105174) (lf 128108474179749) (lf 128108474179749)) (lf 3178841)) (node (node (lf 123705863954585) (lf 1035951066443415580) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436465227) (lf 5460866824533992112136) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 127554086961184) (lf 69826572574767) (lf 69826572574767)) (lf 1008889888475185176))) (node (node (node (lf 684626317392527492) (lf 1117009265149542484) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131953275027600) (lf 981896874993221690) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804116066455) (lf 8191020978444014092300) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 891817192172601406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 981868287690752024) (lf 12013707411) (lf 12013707411)) (node (lf 139650796011694) (lf 9150593979034708475980) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699612375) (lf 1044926382947483668) (lf 140202699612375) (lf 140202699612375)) (lf 3309863)) (node (node (lf 1269787) (lf 1116992771199516700) (lf 1269787) (lf 1269787)) (node (lf 15637979273) (lf 8855473100950141190230) (lf 15637979273) (lf 15637979273)) (node (lf 128108608643239) (lf 7010483408616565243930) (lf 128108608643239) (lf 128108608643239)) (lf 3424615)) (node (node (lf 11476983971) (lf 1117024657037197340) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 101166076330020) (lf 131407411994831) (lf 131407411994831)) (lf 9328607260))))) (node (node (node (node (node (lf 155653) (lf 119856096296988) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 963870381587251254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192781) (lf 7010456377123196321800) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 828755801064947750) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 1008923970718318603) (lf 614411) (lf 614411)) (node (lf 1499315) (lf 963886874261880890) (lf 1499315) (lf 1499315)) (node (lf 1108007568553853078) (lf 6051225687487578062860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712007864) (lf 999907981276201030) (lf 16712007864) (lf 16712007864))) (node (node (lf 12013756563) (lf 1080947480969297944) (lf 12013756563) (lf 12013756563)) (node (lf 2621502) (lf 9371981929517390020684) (lf 2621502) (lf 2621502)) (node (lf 9371954918371161194702) (lf 855785094202769428) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195179)) (node (node (lf 85232590957989897410068490) (lf 119852807700508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127556637982856) (lf 9372026971011221946454) (lf 127556637982856) (lf 127556637982856)) (node (lf 128108608413863) (lf 828753601236353050) (lf 128108608413863) (lf 128108608413863)) (lf 3457387))) (node (node (node (lf 1335431) (lf 981884783653765174) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 9371864823832450269238) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 7674593206973476683784) (lf 15101206673) (lf 15101206673)) (node (lf 132507124957392) (lf 127555698212902) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 647185) (lf 1053965467167572064) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 1144031961552699450) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987481624) (lf 7453232280287582666764) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326211) (lf 1044949475510583358) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 8855392002071987912728) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 8634058127770183745620) (lf 15235375299) (lf 15235375299)) (node (lf 15101313184) (lf 6125039690877872898070) (lf 15101313184) (lf 15101313184)) (lf 3408193)) (node (node (lf 2214846487) (lf 1117004865827602460) (lf 2214846487) (lf 2214846487)) (node (lf 129207314800843) (lf 9371981937213971415130) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257893) (lf 747685504979615776) (lf 15638257893) (lf 15638257893)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 126452897726522) (lf 4630683653) (lf 4630683653)) (node (lf 128654337392778) (lf 9371909859828724056118) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569875) (lf 101164197281800) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1044943976610185258) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 83566776254488) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 1117024657037197370) (lf 135802505322663) (lf 135802505322663)) (node (lf 745549) (lf 7674737324360576057356) (lf 745549) (lf 745549)) (node (lf 3162383) (lf 127557308186704) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 8486511163792654336024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369674949) (lf 8855473099850629562452) (lf 15369674949) (lf 15369674949)) (node (lf 15772442819) (lf 1044926383081701398) (lf 15772442819) (lf 15772442819)) (lf 3162443)) (node (node (lf 12819095703) (lf 1080981565829988380) (lf 12819095703) (lf 12819095703)) (node (lf 5167947789) (lf 9371999957110039068772) (lf 5167947789) (lf 5167947789)) (node (lf 131407411765419) (lf 7674701306558673305632) (lf 131407411765419) (lf 131407411765419)) (lf 83571943637016))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 8634112154473037873206) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 6051198665889813790732) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783959) (lf 999907980739330118) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940553) (lf 8043600154838469885976) (lf 14026940553) (lf 14026940553)) (node (lf 1414162721943142426) (lf 8265123241897275113548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424395685918) (lf 6051252713483388846100) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326231)) (node (node (lf 101715631349911) (lf 9372062965723380514840) (lf 101715631349911) (lf 101715631349911)) (node (lf 14430101703) (lf 8412724221582542372950) (lf 14430101703) (lf 14430101703)) (node (lf 127558718357668) (lf 1044939577221431318) (lf 127558718357668) (lf 127558718357668)) (lf 3277151)) (node (node (lf 123156108132496) (lf 1053967664244621340) (lf 123156108132496) (lf 123156108132496)) (node (lf 6375989323) (lf 792714907404632072) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 7010510435711887654948) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1053925885017407512)))) (node (node (node (node (lf 286731) (lf 131950724382748) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 1035927976698921014) (lf 15369281699) (lf 15369281699)) (node (lf 14027448525) (lf 7010483398720960593928) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762365821102) (lf 891809494383247398) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1663115) (lf 1117010364392734806) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1035944469373550650) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 7010456379322219577356) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563640382) (lf 127557308973136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182728842672787832836) (lf 8265060162915189489688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4765294659) (lf 9372062994310682837068) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918370892693662) (lf 1044939577087213588) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3457325)) (node (node (lf 119857371897994) (lf 128649974464540) (lf 119857371897994) (lf 119857371897994)) (node (lf 50033081294923) (lf 8634085152666482901082) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941383) (lf 127555698114586) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 1597579) (lf 1597579)) (node (lf 2617548809) (lf 8412670160794827784246) (lf 2617548809) (lf 2617548809)) (node (lf 1728595) (lf 765686709349597192) (lf 1728595) (lf 1728595)) (node (lf 132506722107568) (lf 1044939578295173158) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1187979) (lf 1144037459715145824) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 1144034160575987770) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 101166882062348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 8191291225207982391364) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546404981246148614) (lf 8265105198911463276568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 7674566193072293806102) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 4228112411) (lf 1008922871206674460) (lf 4228112411) (lf 4228112411)) (node (lf 8634058124478226456714) (lf 9372063002007264231514) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136905372803301) (lf 891809493980594208) (lf 136905372803301) (lf 136905372803301)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 136348770959418) (lf 11074084997) (lf 11074084997)) (node (lf 20133003276) (lf 8634058111277509328950) (lf 20133003276) (lf 20133003276)) (node (lf 5973385285) (lf 7305766411889671651336) (lf 5973385285) (lf 5973385285)) (node (lf 8121147447) (lf 12349472856) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 981868287690506264) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 8265096220299510841420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794653) (lf 5903633724897170210836) (lf 794653) (lf 794653)) (lf 3293455)) (node (node (lf 48929945346069) (lf 9371954879332323426328) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289221) (lf 9150639019429028773972) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542276) (lf 936845489583292438) (lf 195719848542276) (lf 195719848542276)) (lf 3178833)) (node (node (lf 2214846489) (lf 1026940568519524380) (lf 2214846489) (lf 2214846489)) (node (lf 114912724033677) (lf 9371999958209550696550) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857655943338) (lf 7674728328156437577760) (lf 130857655943338) (lf 130857655943338)) (lf 83572212318232))) (node (node (node (lf 1630343) (lf 1008922871206674443) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 9150639002936354357302) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038389123694614) (lf 828743704692031500) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 114361021169744) (lf 16577650871) (lf 16577650871))) (node (node (lf 7674638256168252833928) (lf 8633895965198249279512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 8855419052257054507084) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862875) (lf 720657310145576980) (lf 140202833862875) (lf 140202833862875)) (lf 3277083)) (node (node (lf 101715094446217) (lf 963870381587218460) (lf 101715094446217) (lf 101715094446217)) (node (lf 15637995717) (lf 9150593984532266614870) (lf 15637995717) (lf 15637995717)) (node (lf 61029808136231) (lf 1044949472826228758) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 2617548835) (lf 1053968763756265500) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 666607517547266056) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 882802294994272292) (lf 132507192090799) (lf 132507192090799)) (lf 1116976279800709144)))) (node (node (node (node (lf 548899) (lf 139647305891868) (lf 548899) (lf 548899)) (node (lf 3691372583) (lf 7822338321638029361206) (lf 3691372583) (lf 3691372583)) (node (lf 16174948559) (lf 8191075019440519381000) (lf 16174948559) (lf 16174948559)) (node (lf 202317723713616) (lf 1071953479478394918) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 112709673787525) (lf 1008926172627337306) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466533) (lf 1144030862041055290) (lf 1466533) (lf 1466533)) (node (lf 66526963769429) (lf 6051252709085342334988) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 130857454469230) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10268876947) (lf 9150503878454858579992) (lf 10268876947) (lf 10268876947)) (node (lf 13356277955) (lf 8486466160781729382484) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 936830092259754004) (lf 6510338129) (lf 6510338129)) (lf 3424567)) (node (node (lf 18143888236557) (lf 954875276826345500) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 8486529214475047567450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394310) (lf 828752502127362080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1144014369970962486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 19864518664) (lf 9150539923744552026166) (lf 19864518664) (lf 19864518664)) (node (lf 14430150867) (lf 909823890879496200) (lf 14430150867) (lf 14430150867)) (node (lf 1666396739890462770) (lf 127554489614374) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 1117015860944044090) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 127555161128972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 1044949476047454278) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879251) (lf 8855401009271242670104) (lf 118207768879251) (lf 118207768879251)) (node (lf 13758931139) (lf 9150593983432754987092) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 792723704437309462) (lf 7181492323) (lf 7181492323)) (lf 3260741)) (node (node (lf 6375858207) (lf 1080980466318344220) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 9371981940512506298464) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 127555161292832) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 981896878281670732) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 8486511180285328752694) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 1044939576281907208) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 891817191635730494) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 1053925882802176024) (lf 5435957257) (lf 5435957257)) (node (lf 12416639129) (lf 8855392030659290234956) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 675621313871790100) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 18143619751945) (lf 9371972893730832941080) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687948871) (lf 9372062998708729348180) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474425541) (lf 1071953478404653078) (lf 128108474425541) (lf 128108474425541)) (lf 3342673)) (node (node (lf 2214797329) (lf 1117012562409111580) (lf 2214797329) (lf 2214797329)) (node (lf 112713499443340) (lf 9150666053121420951658) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574827) (lf 1044943975939096608) (lf 69826572574827) (lf 69826572574827)) (lf 963853892201398296))) (node (node (node (lf 9739988966106397196292) (lf 1080980467862077524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16107577518) (lf 9372062982216054931510) (lf 16107577518) (lf 16107577518)) (node (lf 135804653068487) (lf 7453151215494289850380) (lf 135804653068487) (lf 135804653068487)) (node (lf 25233924214) (lf 130853695766616) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 918817891968040984) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833775) (lf 8486511192379956658252) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025162911) (lf 1044925283435839508) (lf 123710025162911) (lf 123710025162911)) (lf 3162407)) (node (node (lf 828746454143238280) (lf 1035927976698888220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15637995657) (lf 9150611998930776129622) (lf 15637995657) (lf 15637995657)) (node (lf 13208400242012120989734) (lf 1071984264730230806) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539301)) (node (node (lf 11476967587) (lf 1080992560946429980) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735759) (lf 96768029818916) (lf 140203907735759) (lf 140203907735759)) (lf 100059182235659)))) (node (node (node (node (lf 1204357) (lf 954863185621057590) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 8412634131997808754742) (lf 100617059360931) (lf 100617059360931)) (node (lf 132506252353741) (lf 1044925282630533128) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 909828290939273254) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112159649513604) (lf 1144034161180262490) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515669) (lf 1035945568885194810) (lf 1515669) (lf 1515669)) (node (lf 12691900407449987498068) (lf 720652912099065868) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1148553160883421374) (lf 8191246185913173721150) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117108257235077) (lf 8265096191712208519192) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624729795) (lf 9371909876321398472788) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 127553281654804) (lf 6510223393) (lf 6510223393)) (lf 3473723)) (node (node (lf 2214830093) (lf 1026932871938015260) (lf 2214830093) (lf 2214830093)) (node (lf 120410282221763) (lf 9371972930014716657754) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266164902) (lf 792724804620042272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539315))) (node (node (node (lf 2483101701) (lf 119856096297018) (lf 2483101701) (lf 2483101701)) (node (lf 129204361715875) (lf 8412679167994082541622) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698602707) (lf 127555161096200) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 96768432472106) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 1144046255808168048) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 1144039658134208570) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410617757850) (lf 936849886958714892) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195149) (lf 1044949476315889738) (lf 3195149) (lf 3195149))) (node (node (lf 6715326495144419672198) (lf 8634058094784834912280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377182403) (lf 8855464092651374805076) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 828753600967917590) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 14966595743) (lf 1008923970718318620) (lf 14966595743) (lf 14966595743)) (node (lf 5167996941) (lf 9372063005305799114848) (lf 5167996941) (lf 5167996941)) (node (lf 1630363545429098538) (lf 909828290536620064) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506559))) (node (node (node (lf 1105927) (lf 1035940073810214988) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 8634103147273783115830) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 127552476348424) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130791) (lf 1071961176730878014) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 819738698957897752) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 8265105227498765598796) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451415) (lf 7010456383720266088468) (lf 69825364451415) (lf 69825364451415)) (lf 3211543)) (node (node (lf 88520954929301) (lf 9371981900930087698456) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027736550504854511622) (lf 8634058128869695373398) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127558718603460) (lf 127555698081814) (lf 127558718603460) (lf 127558718603460)) (lf 3227993)) (node (node (lf 123705863905425) (lf 1053965465221333020) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465223) (lf 792710509358055432) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 1044957170078826528) (lf 69826438324327) (lf 69826438324327)) (lf 1008889888743620632))) (node (node (node (lf 1138699) (lf 1144030862645379156) (lf 1138699) (lf 1138699)) (node (lf 16107577488) (lf 1008918473160097850) (lf 16107577488) (lf 16107577488)) (node (lf 1108007568553951430) (lf 1044916486805815308) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712122600) (lf 104465953390654) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161191059) (lf 1008889885857628184) (lf 14161191059) (lf 14161191059)) (node (lf 139650796011678) (lf 9371954907919625748556) (lf 139650796011678) (lf 139650796011678)) (node (lf 122610245099679) (lf 792727002838024212) (lf 122610245099679) (lf 122610245099679)) (lf 3375401)) (node (node (lf 50029859676187) (lf 1144014369366392860) (lf 50029859676187) (lf 50029859676187)) (node (lf 15638077577) (lf 9150621006130030886998) (lf 15638077577) (lf 15638077577)) (node (lf 135805726957799) (lf 7305631313796454940698) (lf 135805726957799) (lf 135805726957799)) (lf 3457383)) (node (node (lf 12013854883) (lf 1144046255204073500) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 7674521149379438624776) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 127555698196516) (lf 131407411994799) (lf 131407411994799)) (lf 112159514787868))))) (node (node (node (node (node (lf 548869) (lf 123154631229468) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 981884780365168694) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502292496) (lf 6125039683181291503624) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9372026984762366017742) (lf 765703202024013862) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1155211) (lf 1008923973604081750) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 981901273039798330) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 6272586616372495335436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 127556637884486) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 1116976278525132824) (lf 14161240211) (lf 14161240211)) (node (lf 21475344416) (lf 9150639015030982262860) (lf 21475344416) (lf 21475344416)) (node (lf 8265145767599913156766) (lf 101165002588180) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260715)) (node (node (lf 120407194820755) (lf 123151745237020) (lf 120407194820755) (lf 120407194820755)) (node (lf 127557309087880) (lf 9372062999808240975958) (lf 127557309087880) (lf 127557309087880)) (node (lf 131407143526599) (lf 855780696558911514) (lf 131407143526599) (lf 131407143526599)) (lf 3162479))) (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 7896161326730020814902) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948497) (lf 747672310840082440) (lf 16174948497) (lf 16174948497)) (node (lf 132507124957360) (lf 1071957877524906022) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 647199) (lf 1080987064931844192) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1008926169741606970) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 747674509863337996) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 999903577189843006) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 9150539907251877609496) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 8855419056655101018196) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 792721505414021142) (lf 123709957996704) (lf 123709957996704)) (lf 3440961)) (node (node (lf 4228128799) (lf 1144026463994478620) (lf 4228128799) (lf 4228128799)) (node (lf 129207314768067) (lf 9150639022727563657306) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803303) (lf 1044926383752790048) (lf 136905372803303) (lf 136905372803303)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 128651921014842) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 8265123229802647207990) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043744303020015894674) (lf 999900281473581064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 104465954111550) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 918817891967795224) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 1144046255204073530) (lf 135801968320663) (lf 135801968320663)) (node (lf 745501) (lf 1044943974596919308) (lf 745501) (lf 745501)) (node (lf 3211535) (lf 1071984268622544976) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 8634085116382599184408) (lf 1253401) (lf 1253401)) (node (lf 14295801989) (lf 9150621005030519259220) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 792727002972241942) (lf 15772442787) (lf 15772442787)) (lf 3195211)) (node (node (lf 14966579351) (lf 1117010363385823260) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082885) (lf 9372026978707803340900) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 855771896036704288) (lf 129207851638955) (lf 129207851638955)) (lf 83572212072472))) (node (node (node (lf 1122439) (lf 963886877818667092) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 8855473083357955145782) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 6124985642184786214924) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 127556637818950) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 8264961083723387158552) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 8412697194487219961932) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 828750302298767380) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162395)) (node (node (lf 101715094462601) (lf 100059450884124) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 1044943975268007958) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 1008894837821472912) (lf 1080989262411497500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449731147) (lf 828743704423596040) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 747687704002871332) (lf 132507192090855) (lf 132507192090855)) (lf 1080947482513244184)))) (node (node (node (node (lf 548875) (lf 136348502523932) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 1053942375476838454) (lf 15369281669) (lf 15369281669)) (node (lf 123709085573325) (lf 7231844327605877866504) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762097385646) (lf 909823892892762150) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155085) (lf 1117010364661170262) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 1053958868151468090) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 7305604284502109274124) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563509310) (lf 122058139484248) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 83418980732527781374738436) (lf 8412634115505134338072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033730115) (lf 8043744303011894837332) (lf 5033730115) (lf 5033730115)) (node (lf 9371950412022486253726) (lf 8781505944386189901844) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522861)) (node (node (lf 119857170497674) (lf 131948912001052) (lf 119857170497674) (lf 119857170497674)) (node (lf 58829979623499) (lf 8855446081551400173658) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 1044943975536443418) (lf 135805726941351) (lf 135805726941351)) (lf 3408241))) (node (node (node (lf 1335443) (lf 1080963975187660854) (lf 1335443) (lf 1335443)) (node (lf 19864535076) (lf 8486457137089800208438) (lf 19864535076) (lf 19864535076)) (node (lf 5839167571) (lf 101166882029576) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1044946175365038118) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 1117018060974129252) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503480342) (lf 1026943867054456890) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 855780695619387404) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 999906875724726340) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279848181766) (lf 8412679151501408124952) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953940565911115702338) (lf 8486511196778003169364) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6913040483) (lf 720658409657204758) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 6375596059) (lf 1026937269984591900) (lf 6375596059) (lf 6375596059)) (node (lf 8634058123378647646346) (lf 9150612004428334268512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175145189) (lf 909823892490108960) (lf 16175145189) (lf 16175145189)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 139647305891898) (lf 13221568645) (lf 13221568645)) (node (lf 20132954124) (lf 8855419040162426601526) (lf 20132954124) (lf 20132954124)) (node (lf 5973385237) (lf 7674701293364533772296) (lf 5973385237) (lf 5973385237)) (node (lf 8523800679) (lf 15570763952) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1008889885857382424) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 8412670172889455689804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696397) (lf 6124994653782087483412) (lf 696397) (lf 696397)) (lf 3326223)) (node (node (lf 18143619768329) (lf 8486529178191163850776) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182341) (lf 9371999948313946046548) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542244) (lf 96767090294806) (lf 195719848542244) (lf 195719848542244)) (lf 3211601)) (node (node (lf 2214830105) (lf 1035947767908483100) (lf 2214830105) (lf 2214830105)) (node (lf 114362968260804) (lf 9150666050922397696102) (lf 114362968260804) (lf 114362968260804)) (node (lf 129207784521898) (lf 882793493800976416) (lf 129207784521898) (lf 129207784521898)) (lf 918817895927611416))) (node (node (node (lf 1122313) (lf 1008922874092453972) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 9371999931821271629878) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 7010429357724455305228) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 127557308907600) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1204243) (lf 8855256894083166552088) (lf 1204243) (lf 1204243)) (node (lf 4228309039) (lf 9150566957436944203852) (lf 4228309039) (lf 4228309039)) (node (lf 123710025195679) (lf 8191075026037589147668) (lf 123710025195679) (lf 123710025195679)) (lf 3211553)) (node (node (lf 101715631349897) (lf 981884780365135900) (lf 101715631349897) (lf 101715631349897)) (node (lf 13356277897) (lf 9371954913417183887446) (lf 13356277897) (lf 13356277897)) (node (lf 13208400242012121219142) (lf 999881586957287446) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845)) (node (node (lf 2885984291) (lf 1080990361923141660) (lf 2885984291) (lf 2885984291)) (node (lf 14027448523) (lf 1044916486537379848) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735783) (lf 891809494249029668) (lf 140203907735783) (lf 140203907735783)) (lf 1143997877296545816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618299446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 7896125297933001785398) (lf 6912598055) (lf 6912598055)) (node (lf 15101206733) (lf 1044923083607244808) (lf 15101206733) (lf 15101206733)) (node (lf 24696987758) (lf 855785095410728998) (lf 24696987758) (lf 24696987758))) (node (node (lf 79174300680324) (lf 1035947767908483083) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466517) (lf 981902372551442490) (lf 1466517) (lf 1466517)) (node (lf 53332287332377) (lf 828750301761896460) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204243271870) (lf 8191237178713918963774) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 117108257235091) (lf 9371864807339775852568) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624713411) (lf 8634040113371674230868) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 8191291198819703324692) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 2214830107) (lf 963882476215304220) (lf 2214830107) (lf 2214830107)) (node (lf 113813212455107) (lf 8634103167064992415834) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266394278) (lf 738678305724858400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091))) (node (node (node (lf 1089541) (lf 1144014370239397942) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9371900852629469298742) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 936845488643768328) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1044957170481479718) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 1117019160754192486) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 1144037459110920250) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244874) (lf 855785093665898508) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 127556637098054) (lf 3260681) (lf 3260681))) (node (node (lf 100615985504407) (lf 9150548914451132366872) (lf 100615985504407) (lf 100615985504407)) (node (lf 14295802051) (lf 9371954912317672259668) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 738672808166719510) (lf 15504023779) (lf 15504023779)) (lf 3342661)) (node (node (lf 10805829787) (lf 1117009263874179100) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 9150639026026098540640) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1071953479075741728) (lf 1925227) (lf 1925227)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1008918475777507404) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 9150593966940080570422) (lf 7449468971) (lf 7449468971)) (node (lf 14295908548) (lf 936823495189987336) (lf 14295908548) (lf 14295908548)) (node (lf 7986798647) (lf 909831590145245246) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1080947480969052184) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 9150539935839179931724) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 1044917586854330388) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 48930482233365) (lf 8634112137980363456536) (lf 48930482233365) (lf 48930482233365)) (node (lf 12027664488512300269574) (lf 8265123247394833252438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474425509) (lf 855785094336987158) (lf 128108474425509) (lf 128108474425509)) (lf 3359063)) (node (node (lf 6509830169) (lf 1144034160575987740) (lf 6509830169) (lf 6509830169)) (node (lf 114362968211596) (lf 9372063010803357253738) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856929871) (lf 936836689329520672) (lf 62129856929871) (lf 62129856929871)) (lf 981868290710913048))) (node (node (node (lf 10268778629) (lf 1080980468130512980) (lf 10268778629) (lf 10268778629)) (node (lf 131953275027600) (lf 954875276826345530) (lf 131953275027600) (lf 131953275027600)) (node (lf 122609976533143) (lf 7674512144379207122956) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161176) (lf 130857454403694) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 954846689523875864) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 8634085144969901506636) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 792724803814735892) (lf 140202833862863) (lf 140202833862863)) (lf 3227943)) (node (node (lf 828750302635278472) (lf 1053942375476805660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15638077637) (lf 9371972927815693402198) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777123) (lf 6051252716781923729434) (lf 131407277777123) (lf 131407277777123)) (lf 3359079)) (node (node (lf 12013838499) (lf 1117021358502264860) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 792716006916276232) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735727) (lf 127555161325604) (lf 140203907735727) (lf 140203907735727)) (lf 100064886702108)))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 8633995060882726027318) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085556881) (lf 792724803009429512) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 936849888703545382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 139275) (lf 1144034161448697946) (lf 139275) (lf 139275)) (node (lf 12416491669) (lf 1053959967663112250) (lf 12416491669) (lf 12416491669)) (node (lf 12691792317210438565912) (lf 792723703766220812) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195139) (lf 1044943977952362558) (lf 3195139) (lf 3195139))) (node (node (lf 14295441557) (lf 8412670144302153367576) (lf 14295441557) (lf 14295441557)) (node (lf 14161600707) (lf 8265123246295321624660) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1044957169273520148) (lf 53332287299617) (lf 53332287299617)) (lf 3522875)) (node (node (lf 1946329101) (lf 1035940071326973980) (lf 1946329101) (lf 1946329101)) (node (lf 129206375243971) (lf 8634112174264247173210) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 828753601639006240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 123154362794042) (lf 4630585349) (lf 4630585349)) (node (lf 95668988559498) (lf 8486466144289054965814) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 1071953477465128968) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 127555161374762) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1144050653854679160) (lf 1433735) (lf 1433735)) (node (lf 135802102669463) (lf 1117019159478976570) (lf 135802102669463) (lf 135802102669463)) (node (lf 999919527894007962) (lf 101164465717260) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 127556905533514) (lf 3244301) (lf 3244301))) (node (node (lf 7895918115861830975622) (lf 9150566928849641881624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14295867589) (lf 9150611997831264501844) (lf 14295867589) (lf 14295867589)) (node (lf 15772475619) (lf 7010510428015306260502) (lf 15772475619) (lf 15772475619)) (lf 3260743)) (node (node (lf 10671579287) (lf 1026938369496236060) (lf 10671579287) (lf 10671579287)) (node (lf 5436448837) (lf 9150621013826612281444) (lf 5436448837) (lf 5436448837)) (node (lf 1630361895557480490) (lf 101165807894560) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539327))) (node (node (node (lf 73735) (lf 1117004866834595916) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 14295793812) (lf 5534689831825006821388) (lf 14295793812) (lf 14295793812)) (node (lf 16712130775) (lf 936856486444400708) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940557) (lf 7527091320773662916632) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 8486466156383682871372) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418591) (lf 7305604288900155785236) (lf 69825364418591) (lf 69825364418591)) (lf 3227927)) (node (node (lf 84122774184073) (lf 9150638986443679940632) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217821735768159698950) (lf 8855419057754612645974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718603428) (lf 7305766419586253045782) (lf 127558718603428) (lf 127558718603428)) (lf 3277145)) (node (node (lf 88521290481808) (lf 1080987063388209180) (lf 88521290481808) (lf 88521290481808)) (node (lf 6376005711) (lf 630578720528236552) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 1071984265401319456) (lf 61030076833871) (lf 61030076833871)) (lf 1026904286984699928))) (node (node (node (lf 106507) (lf 981902375571374166) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1026932871938015290) (lf 3959873587) (lf 3959873587)) (node (lf 999917328870719638) (lf 8781316788803793485836) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708339384) (lf 127556101013566) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10403111059) (lf 1026904284635545624) (lf 10403111059) (lf 10403111059)) (node (lf 139650795946142) (lf 9150611993433217990732) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699612367) (lf 855780696156258324) (lf 140202699612367) (lf 140202699612367)) (lf 3408169)) (node (node (lf 50031738724379) (lf 112155286781980) (lf 50031738724379) (lf 50031738724379)) (node (lf 127557309087940) (lf 9371981935014948159574) (lf 127557309087940) (lf 127557309087940)) (node (lf 131407277777095) (lf 720660608680460314) (lf 131407277777095) (lf 131407277777095)) (lf 3359083)) (node (node (lf 15235080355) (lf 1144050653250650140) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 675614716802023432) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485263) (lf 1044946175230820388) (lf 140203773485263) (lf 140203773485263)) (lf 116557292929052))))) (node (node (node (node (node (lf 155655) (lf 126452897726492) (lf 155655) (lf 155655)) (node (lf 303109) (lf 1008906378532044854) (lf 303109) (lf 303109)) (node (lf 12396716465226540220432) (lf 792721504474497032) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372026984762366017710) (lf 101166882275366) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269899) (lf 1035945571099918422) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1008922871206674490) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 792718206208000012) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 936859785516154954) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 1143997876692008984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475344416) (lf 9371999943915899535436) (lf 21475344416) (lf 21475344416)) (node (lf 9371954918371161194654) (lf 127555698065428) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309867)) (node (node (lf 86871821664394) (lf 125351036928028) (lf 86871821664394) (lf 86871821664394)) (node (lf 127557309071496) (lf 8412724223781565628506) (lf 127557309071496) (lf 127557309071496)) (node (lf 131407143526567) (lf 127555161243674) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 1204363) (lf 1008906381418037302) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 8043735279319965663286) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 8191102041038283653128) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 7305766428382346068006) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 647215) (lf 1117015861950873696) (lf 647215) (lf 647215)) (node (lf 11437260579116744491030) (lf 1026940568519524410) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376087627) (lf 828755799320117260) (lf 6376087627) (lf 6376087627)) (node (lf 3449251) (lf 127556100227134) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 9371900836136794882072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042021443) (lf 9150566961834990714964) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709957996704) (lf 828750302432985110) (lf 123709957996704) (lf 123709957996704)) (lf 3473729)) (node (node (lf 6375612447) (lf 963886874261880860) (lf 6375612447) (lf 6375612447)) (node (lf 8043708269824413548682) (lf 9371999951612480929882) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145191) (lf 792727003643330592) (lf 16175145191) (lf 16175145191)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 128652189450298) (lf 9463472261) (lf 9463472261)) (node (lf 2885984269) (lf 8412697182392592056374) (lf 2885984269) (lf 2885984269)) (node (lf 1744981) (lf 127555697967112) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 108864000622662) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 954846689523630104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 1144050653250650170) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794709) (lf 936825694213242892) (lf 794709) (lf 794709)) (node (lf 3244303) (lf 127558247759960) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 8855446045267516456984) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543813) (lf 9371981933915436531796) (lf 15369543813) (lf 15369543813)) (node (lf 8634112179769926238370) (lf 101166882144278) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363)) (node (node (lf 14966841503) (lf 1144031961552699420) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 9372063007504822370404) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139978) (lf 8191210140623480274976) (lf 130857656139978) (lf 130857656139978)) (lf 819738704125280280))) (node (node (node (lf 1237127) (lf 981901276328181844) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 9150620988537844842550) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 6272559594774731063308) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 1071965574777389126) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027071633) (lf 8412535036313332006936) (lf 14027071633) (lf 14027071633)) (node (lf 4228341815) (lf 8486484170782192386124) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 7010483405318030360596) (lf 123710025195735) (lf 123710025195735)) (lf 3195163)) (node (node (lf 88520954912905) (lf 918834384642424860) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466157489704943750) (lf 8634085150467459645526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 56631493189671) (lf 1044946174291296278) (lf 56631493189671) (lf 56631493189671)) (lf 3342687)) (node (node (lf 123156108083344) (lf 1117018059967332380) (lf 123156108083344) (lf 123156108083344)) (node (lf 6375989319) (lf 7010429355525432049672) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 101166882258980) (lf 140203907735787) (lf 140203907735787)) (lf 1080947482781679640)))) (node (node (node (node (lf 286739) (lf 136348770959388) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1080963973643714614) (lf 125355399856260) (lf 125355399856260)) (node (lf 132505178595533) (lf 7674566185375712411656) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372022478413690945710) (lf 96768164036646) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5167620109) (lf 1144031962157006934) (lf 5167620109) (lf 5167620109)) (node (lf 12416606373) (lf 1080980466318344250) (lf 12416606373) (lf 12416606373)) (node (lf 53332287348761) (lf 693631314334793740) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310388959) (lf 15570763864) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10182981044251920580612) (lf 8486421091800106762264) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1044943975133790228) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 981871590588432522) (lf 136347495383068) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 127553684307994) (lf 131407143297191) (lf 131407143297191)) (lf 3441009))) (node (node (node (lf 1597587) (lf 1116992772206690358) (lf 1597587) (lf 1597587)) (node (lf 162730271342600) (lf 8634031089679745056822) (lf 162730271342600) (lf 162730271342600)) (node (lf 6107603027) (lf 855780695350951944) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1044949473899970598) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 1053968765970890854) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 1035951066443415610) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 882802293383659532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 1044946177512521798) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 8486466127796380549144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953868503918561476612) (lf 8634085149367948017748) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 8191075027137100775446) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 4228112407) (lf 1035944469373550620) (lf 4228112407) (lf 4228112407)) (node (lf 8634058124478159274122) (lf 9371972933313251541088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016101) (lf 96767761383456) (lf 16712016101) (lf 16712016101)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 954875280248963148) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 9371927874227233570870) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 855758701897170952) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 130854233178222) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 1026904284635299864) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 8486457149184428113996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696349) (lf 828744804740546580) (lf 696349) (lf 696349)) (lf 3178773)) (node (node (lf 48930482233367) (lf 8855464059666025971736) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 999895884366594070) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244369)) (node (node (lf 2214830097) (lf 1053962166686400540) (lf 2214830097) (lf 2214830097)) (node (lf 936861435992506508) (lf 9372026979807314968678) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8191237162221244547104) (lf 1957999) (lf 1957999)) (lf 918817896196046872))) (node (node (node (lf 1140924421) (lf 1035944471588290644) (lf 1140924421) (lf 1140924421)) (node (lf 16040583343) (lf 9150666024534118629430) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631447) (lf 7231790286609372577804) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 122057602613336) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 9150404799263056248856) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 9371927886321861476428) (lf 8523341879) (lf 8523341879)) (node (lf 123710025162959) (lf 1044923084412551188) (lf 123710025162959) (lf 123710025162959)) (lf 3244321)) (node (node (lf 720660063086346376) (lf 1008906378532012060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15638077639) (lf 8486529212276024311894) (lf 15638077639) (lf 15638077639)) (node (lf 13208400242012121219110) (lf 127553415872534) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613)) (node (node (lf 2886000675) (lf 1117019159478976540) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 5903633718300100444168) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058063) (lf 909823892758544420) (lf 132507192058063) (lf 132507192058063)) (lf 100059182235655)))) (node (node (node (node (lf 1106053) (lf 100064886734902) (lf 1106053) (lf 1106053)) (node (lf 6912663591) (lf 8043699250522946633782) (lf 6912663591) (lf 6912663591)) (node (lf 16174948557) (lf 792723703497785352) (lf 16174948557) (lf 16174948557)) (node (lf 202317723713616) (lf 882806693175001126) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 918813498284261508) (lf 1117012563415990362) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12013838485) (lf 1008923970718318650) (lf 12013838485) (lf 12013838485)) (node (lf 66526426865689) (lf 7010483400919983849484) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243140798) (lf 1044942878440718398) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14295408787) (lf 7896161310237346398232) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 8855401042256591503444) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1044949472692011028) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 15944730714125) (lf 981896874993221660) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 8855464095949909688410) (lf 120410416455883) (lf 120410416455883)) (node (lf 8781695141208057757862) (lf 8191093047033168429088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859))) (node (node (node (lf 872488965) (lf 116557292929082) (lf 872488965) (lf 872488965)) (node (lf 7181131819) (lf 8043744286519220420662) (lf 7181131819) (lf 7181131819)) (node (lf 14295916739) (lf 96766150770696) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 101166882308138) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 1144040758518464614) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 1053967664244621370) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244826) (lf 882806691430170636) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326217) (lf 1044957172628963398) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 9371909843336049639448) (lf 118209782161559) (lf 118209782161559)) (node (lf 15369543875) (lf 8486529211176512684116) (lf 15369543875) (lf 15369543875)) (node (lf 15772459235) (lf 1044925283570057238) (lf 15772459235) (lf 15772459235)) (lf 3162439)) (node (node (lf 10805829783) (lf 1144030862041055260) (lf 10805829783) (lf 10805829783)) (node (lf 5167996997) (lf 9150666047623862812768) (lf 5167996997) (lf 5167996997)) (node (lf 61030076604459) (lf 855785095008075808) (lf 61030076604459) (lf 61030076604459)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1008918476045942860) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 9371954895824997842998) (lf 4228243495) (lf 4228243495)) (node (lf 14295908500) (lf 8191291192222633558024) (lf 14295908500) (lf 14295908500)) (node (lf 7986667575) (lf 999903582692819006) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 1116976278524887064) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297241) (lf 9371900864724097204300) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701915) (lf 6051225691885624573972) (lf 69825498701915) (lf 69825498701915)) (lf 3326229)) (node (node (lf 48929945329673) (lf 8855473066865280729112) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736546106338197510) (lf 8412697199984778100822) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 101165136805910) (lf 125909316706469) (lf 125909316706469)) (lf 3490135)) (node (node (lf 87046200935750735069642768) (lf 1026943867054456860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1695823) (lf 9372063014101892137072) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 999887084515426336) (lf 69826572574823) (lf 69826572574823)) (lf 981868290979348504))) (node (node (node (lf 10268844169) (lf 1117009264881107028) (lf 10268844169) (lf 10268844169)) (node (lf 131953275027600) (lf 963882476215304250) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804653068439) (lf 666609716570521612) (lf 135804653068439) (lf 135804653068439)) (node (lf 25233924184) (lf 882809992917844030) (lf 25233924184) (lf 25233924184))) (node (node (lf 10403094675) (lf 963853888912834584) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 8855446073854818779212) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202833862815) (lf 828753600833699860) (lf 140202833862815) (lf 140202833862815)) (lf 3260711)) (node (node (lf 828750302635262088) (lf 1080963973643681820) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14027366537) (lf 8634112172065223917654) (lf 14027366537) (lf 14027366537)) (node (lf 128108608643271) (lf 828750302701420570) (lf 128108608643271) (lf 128108608643271)) (lf 3408231)) (node (node (lf 15235063971) (lf 1144042956669141020) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485287) (lf 855785095276511268) (lf 140203773485287) (lf 140203773485287)) (lf 3892543495)))) (node (node (node (node (lf 1597573) (lf 963870384875814966) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 8855355989767643299894) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178579089) (lf 828753600028393480) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 101166210547750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253969) (lf 1026943869403299936) (lf 253969) (lf 253969)) (node (lf 1351829) (lf 1080981565829988410) (lf 1351829) (lf 1351829)) (node (lf 12691900403601495457816) (lf 1044925282898968588) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227907) (lf 936853182003937342) (lf 3227907) (lf 3227907))) (node (node (lf 14295408773) (lf 8486457120597125791768) (lf 14295408773) (lf 14295408773)) (node (lf 15235342531) (lf 8412697198885266473044) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 1071984264596013076) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 1302559) (lf 1053954470104891420) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 8855473103149164445786) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404901) (lf 7305658338692754096160) (lf 132506789404901) (lf 132506789404901)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 123154631229498) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 8634040096878999814198) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134419) (lf 855785093397463048) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 909828291207708714) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 1144050654123114616) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 1144040757645852730) (lf 100617327796375) (lf 100617327796375)) (node (lf 794715) (lf 127555697999884) (lf 794715) (lf 794715)) (node (lf 3293453) (lf 1071984268219891786) (lf 3293453) (lf 3293453))) (node (node (lf 7896026202252887867526) (lf 9371927857734559154200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369609413) (lf 9371972926716181774420) (lf 15369609413) (lf 15369609413)) (node (lf 15504007363) (lf 747680007421476886) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 12819095707) (lf 1035945568885194780) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 9371981942711529554020) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 999900283084193824) (lf 131407411962059) (lf 131407411962059)) (lf 9328607239))) (node (node (node (lf 188423) (lf 1117004867103031372) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 9150611981338590085174) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 5682263784414951669772) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1071964475265761348) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 7822239225953552613400) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814629418) (lf 8855401037858544992332) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664186958) (lf 693635712381304852) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3277079)) (node (node (lf 101715094462613) (lf 9371999915328597213208) (lf 101715094462613) (lf 101715094462613)) (node (lf 14430036163) (lf 9150566962934502342742) (lf 14430036163) (lf 14430036163)) (node (lf 1044961022799544484) (lf 855766398478565398) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342681)) (node (node (lf 1008894837821472912) (lf 1117015860944044060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449747535) (lf 5534689829625983565832) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 792724804888477732) (lf 61030076833839) (lf 61030076833839)) (lf 1035911486239457304))) (node (node (node (lf 221195) (lf 981902375839809622) (lf 221195) (lf 221195)) (node (lf 3691405347) (lf 1117004865827602490) (lf 3691405347) (lf 3691405347)) (node (lf 1108007568553951382) (lf 6051207673089068548108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712122552) (lf 909834889216999492) (lf 16712122552) (lf 16712122552))) (node (node (lf 12013723795) (lf 1035911484024504344) (lf 12013723795) (lf 12013723795)) (node (lf 1144019320927797406) (lf 9371972922318135263308) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699579599) (lf 96766956077076) (lf 140202699579599) (lf 140202699579599)) (lf 3457321)) (node (node (lf 85231410240267290920763402) (lf 116553870163996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 114362498449544) (lf 8855491115348650704982) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407277777063) (lf 792723704705744922) (lf 131407277777063) (lf 131407277777063)) (lf 3391851)) (node (node (lf 12013887651) (lf 918834384642457654) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 1044949473765752868) (lf 140203773485231) (lf 140203773485231)) (lf 116557561364508))))))
set_option maxRecDepth 524288 in
private def p33055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e38f875e8ea71c7c3a947358e3e1cd23b2c7650f111d8e3c387628ebb1e1c3ae46f18f0e1bc234ec7ad0d391cbe3d6872e8c671e6c31946a38f2a18ca00ac6a300291a7e34f80148d3b1a7400a4f6781e6017c7b3417f834205fa7ffc0d7008e3d927cac0651f293d8e0dc8f629e7f196c79f4ffd8cba19fa78bc0891e2d3c660448f189e23022478843a781160e9a04dc0850135088603482208753022c1d443ad81160eb2114c069045108960348224844701a4111422780d2089a11ec089047908fe044823e848302241204edf81123b7a121c089048504ee033813a8283019c0a0414380ce050a04bc085012d02660428098827f019c09f413d80ce04f20c4c0870311061e0438186831b021c0c64f258cb63c927fdc26f1f253fe603381b702c604ea37bc1b700ce056c37b417f80fe03c40c8817e9fef150c019470b8f261c2a7fac1b703b9025604280949fe7197433d4fcd80ce06dc0b08fcc9def147c77b4ff180a23fbe04280d901290d9e03583669fdb06ec2864feb887612ea7f4c5e70d311d2638f87489e1b012c7864079809201e27f3c41707991b963d586e49fcb03bc0a381269fc700bc1a74fe1810e07047ea4fdf836e031a7eec1f1041d3f6e1b284808e071c0c11c4ee181123b82364ca0f05d629c2054c6c901513f660258eec9faf03a41f780c69fab03a47e9c3f1018d3f4617789649f9b3f3409d4fcf82c2019c09e8fcd80363e5203cc15d00f11b563c386d49f9702047c44fc98e6e1aba7e3c05d01061a947e04fc58e721d163d687449ee3022412e80c68757022c1d5473b81ca077a272c68709c91b1e0548f7102511b0e05486c30d8e1eac3ce86af0e7601cc0028354875f022c1d74fc380d2097c0634fc187b2017418783569f7f01741ab46cd8d9a02a27dec05d029a04a27ddc6b30e9d1e5e36180a88df31ebc3cb86328d7f1afc37c4fb985a60b2a7dbc05d007a01ca7dac51908113ece3088278940b0bac5024fb18c4209d2383c7650e0d091604482449f5f098c30747318f3a1cc27d6c61d1dd11d0638f87409f57187413c46c58d8a02a27d4c2630c453e9e01c805d01a20644039810b8da2042a7d2cf5106113da60f88f689f471acc35e47a380d21e8a7d0c22d0dfe1e9a7cfc2eb06051ed63da87198f5e1c627cec7530e3e1b0235fc7650d7d3e1606d82709eaf021406d8f849ea31d5c39246ff8f261bfa3ddc0a91eae01ca3d1c25f1ea11da632286728eaf1e943d146cb8d9602a238bc7570ed21eea356c3030d5a1c5a7cdc64f09b21a327ccc27d05e20b827cbc0d91ed91ec63d987b11e751b4636887ad0d613e5606f816100f13e4e1f980c69f230ffc2844f8f81ae3e027aac0af016a3d527c6c06703860adc09d4f6382da037c0ee470381523d8c3814f8b83de15ac10c46f58f3a1bd2359c79d0d653e2602f80a91ee204ba7c3c7b30e2d1aee3d686ba9f0b014404a4f838f5a1c0a7c0c085008e0252352c74101521a943664f7f8d8e02a27bec30b01520d5c3638f7b8f3a1cea7bcc6f90eca1cfa7bbc3f70a193dd6187846706b93dce04583ed018d3dbe7b780a88dbb1e7436e4f718dba1e743634f6f8d923c140934f6d810a3d5236cc7ab0db13dae0548f579eae1aba7b4c26b00d20ad411046eb8f0e1baa7b3c1a9024d1bce3d586f29ecb019403c46e78f5a1b9a122c1f304891cde3d587369ec71eb4362418b810e062a7b0c0af04e11bde07a813a8dbf1b7c3c386f69ebf1b643d586ae9ebb1bb47adc7ad0da13d660448f589e03022c78046a18d421be23bfc7af0efd3d661338240831f021c07e818e9eaf1eac3614f55809e02527a9c06904d63d460f882209e9f01a413581f104451e4630a86a98d521e427a6c6450d163d2e76a86709e930d0c22a4f4788020f327a2c087031d3b5e1fd850c85f7191476b42f985f6030417c4f438bda1a5238ac33d08a91aae35587149e8304740bb41fb83f607f43204f3f8b5219ea79ec13705993cee322868c9e4f3c9c38b46a78f461a9c39283029e7303142854f378cbe0b5433f46ad8d5a1c8279ac1f300a2083a799c6510d193cc618282ab1e5f1c84387c7b30e1d3cb62d886229e57049415547998f3218ca794c6590d293c9e3d9879e9e4b169433d4f2381ca09c2790c5b10cf53c7e353871305551d563d987549e3b190478dc02d005e151a78cc26704793c5e132823e9e2b0d241e64f13873e0f32788c1f304793c3e23a846d020d3c3603280e100f1120e18d84829e17022c1fa831b075d3c2605980c303bd3c1e39e8f058f0e1b7a2c0c5770b021902781c0b9017e00ca0fac1f503ee1902780c3f7075d3bfe035867b0cb619741b34efd87fe031a77dc0fb08893be631a863b08fd3bde1f88ef583761412779c65b0d013bc614b86409ddf037c0db816103bd3bb606f806502da01e23b0c7ab0ec1079e05680bb03c507860f380af03c13bae32c867e9dd3039413c4ee7880a1cdc3d5874a9dcb098c306448381160fd41d3447d890618dc23e450781160c5477245038a0e030c2814ee5878a0fb41d34ee3841a082c0194ee184d2090276fc1f904793b76339854d1db71e843b6c7af0ed93b662088423018d3b5e339868b1dab1e7c769c7b30f613b4616b867e831304140c446758c9619d2767c437087200ca766c27d05ce0b7a765c2170459) (ReplayFast.packedGroup 6 0x2148b787bf05ce05ec41d47bf996a064c6db417ba2de05ec3df845f0116021403d82ed05de2134831883f03a232546dd8197095633946df815d08ea30246dc80cb061e0f843528354a2df021c6bb8d8903a20b9c177883f20c621328b6c26503f2088a8b5c25f22d107fe0ff82010c8145a60f88222a2cf142c0578428a2cb0f94187856b06b9458e2b5835aa2c303cc363515f912a0eba756c08307c61e126e7c51509c537366e685150a3a373a6e6cead0a3237328aec64d0d15456e07291598372031a8abc62104e5455607291538376031a8a8c25d1e21453e01791231d9e04828a6c0df20191ec63d8879ea29715448a4cedb0ce5451e1af8032a26f019c89b5145876a0ecc6374fa79f4e0b6a8a1c61522831aa43d34fa78cba3e9a89fd09f06a944f663b815118b944ee25091398ebe1ada89bc06b08f90ab607380d918e90a9e153862f055944d601b83b501213e9e0dc82f71f4e02c40f2513384d60bda80cc043203144c62e48f0aa25f09ac110512d889e1272894c44f225201ca895c1031e8a13e417c51298da20432893c1b905ed1b1e02f86c6a24b01640194fa785ee0be41378fa6a24714fc890c6690c81447e0de80fd028509ee0df826705ed09ce13d80b104e544762eb8614a237085c70a51198a5a153244ac43b096d21c62e9868a90b30cf422e48099012133c26884c510e2216488a8894a22f0d0c2d784550c76156a88ac4350e29444e21a8454a22309a4788510f853619fa886c76f0f01442e32e9102a2131aa430c51078cf6441631a855ca2070b6433f5101886a115a87fc39f212543f621a845aa1f716b42ad50eb8c8a14dc1cf84b521d6171a87cc4350692116a87bc13721eb19ac24250f38cd60b2a878c34308661162877c34308b943b62108528a1d7173c2698688a1d310cc22b50e786921172872c2830541438e1a48560a1c303dc0c350df883614a286ec66b026e0b2a86dc5370b8d43661cf84b4a1af02bc0c350d58c8a19c2869c72f0e99434629d85390065433e21a84b4a19b17d406350cb8c9219c4864cf510609431e20d8520a18b108429050c3880243060e48524a17f09bc30450bba17612e285ec325079942ee31b8697037e422a85cc36908a942de29b855ca16b020c04090b0a1671d5c3c050b18a5e16f2857c3f90c1142b6331869aa157021406c80c6a153014c04b50a787560ebc18a83d4a00f039c80350a58d761ce23ccc05f08ce1e64783812e8d731b6435c50a38a7a171a850c03d06ae427e7e48072a13b09847d8509b808e025a84cc2630c3e0fcc30444af837a03f40c34189895e062284bc53d0c1542560818186a12710ec27384b4a12305dc09d508f81ee42360da8186a117061c0c58105096942260d180ef08ca04a424f875f0dc540860729020a10f03a413c4ff78a8a3fda842c26320ed420e01780f901f60d9c2c5c5850b161902840c1b920f541fe2a38640a0fb051483dc0e503b941e606081dca0ef187c13c50758cca1a4a839c4f10a410c7e07281dd018209c218ec31f063a1902381c08104a60b74381507188661152837c5f30d253d860608f60a0db03841384fb181d23ec2835c3fb06cd41a606d8f6ca0cf019c0e180c6a0cb00dc03950638cc613c434b5061806e0efc82fc0731f473e8c0485021836e408282ec00300e5416e0e2813aa0b33cbc18150578bfa1a4a82ac1651f1a414e00d8f64a0a314dc2ad504f8386098480a504d8bce172a80bc049202d412e1318270a093098c7d54fdf80ce3f7a823c2611e45411612a8f7ea08700ec0395041838e0bda81fc261038e3f5281ec1c71df940ee306860b0a7a173281cc4330e2940de28e8404a06b0c2c1aa50338bd2031a818c26104e140be07a81429ff7070c0338ffaa05b075c04886bb0dd9004e00983569dfb09bc77e502b8a6e1732814c6d30d79409e1df8090a04b14740eb50238afa0d9a810c16303b9407e0fa820ea03b119c09746338e3a18ca80dc26f0c194066227810ca02f05ac7b25015856e0bda804d00905ed404e34882f8a0230c4c1b3500f88be15941b3500d80963d92805c2f905ee198c804c26f0d25401e28f81e2a00b0fbc1b350038cc61a4a800c0f502753f96210862a9f7b037c7de4fd7882e18aa7e3c6b300e50f2e06e83cb012d3efe394830486330c6418b86409f7b06e40ee4fb58cc63e9e27886929f17037c7bcc1671eeb01247b247b3829a3d9a167c0dd01290b1e1638639059d1ebe7bc83568f5b03640ee47ab87c23f1a3d2c0d308091e761ee8fb489cb0fac272479b80c63e2a3ccc3e31ee91e5e0788fa68f2b068c7f2479380d63f5a3c5c1a31f791e261ed8fbe80e70174039418180fe06020c1c07f03050d66031835886af018c1ab439181060e421aac06306a90d76031835c86b7018c1ad421980c20862097c05f025d04a602f81288257017c095412d80be04b2093c05f024d0e3e041838e812301f40484239810208e21c9c083072501e603380788f0f1e943cc47798f4a1de2389c7a50e251dbe3d2876e8e131ebc384469f8f3a1a7a3adc79d0eb51b4e3ce86d28f0b1eac3cb47438f561e12395c7ab0e851ca639587288e3b1cac38e470d8e561c32380c72b0e011e0e3c987828ef71e4c3bd47718f261dc2351c7b30d451df63d9877c8eeb1ecc3ba471f8e3e1e2a3b3c71f0ecd)) (q (ReplayFast.packedGroup 6 0x30448e882a5189e30dc84e8c5a981f02ec05681e517f630940338c0f029a054c1158cd3053a39ba607cc2500ce34b40a48ceb053a08ac7374bfb80d2019c5fd815102ae05646658d23053a08ac6904bfb817a019c0328c0f029e2fec6008fb117e9303e05e8065181e30547d88c069d070b941684e6f80ce019469a8c19029a3652731c15719e134fe5fa814b17c530d661c80bf017a02ec05680651ad2141421a8f210e2a09e42148c34984b01a40338065184a34fc0a68da29ad301ac0338433090135662d48c13184e1254437c86f042e206a61cc0bf017619748ef4bff97fe3b0405e8ec71f6239ba5ffc06717fe30e46b44c578e5e0cba61cc067017a35c47d88d4e984f209410b88a09827472c3e34bff80d62ffc2328eb100d602f475b8fb11cc52ffe033806b08fa221c05e80bb110230e46138c5718261f4c16b82ff17fe207a609c0bb015a01940a281d503ca304a6a0c599212e166a62bc06700d611f461c888f1102221c05e80bb18ae35043e982d705fe207c1778d609a8302ec0568067028a07540f28d2e98af019c035847d110e220405d80ad05b207943e981d502a2375a613c06700d611f444780bd017601a40328e31184e35040a887d305ae0bfc40f82ef1c5130e632c8c390cf61a4c05e80ad1f56019c035847d110e39bc6a7815105b21f4a61cc6590cf61a5c0328c57213a30e2443d1e100ce01ac23e80691d1a3a0c6ac8e2108ca19fc32d865f110e085c40f51e1817e02ec33f8ffd23bf196428551dd9886053c5fb51db828e2fda672cce5029a054c6674ce599ca05246934ec984321b7c0974bff80ce01945ff82a518a138d671a8eb70ad63b228ecc0bd017601a403382fd058d475e1778f3323ab0c0c8e9c7290f791f2617587c8a3a3075441251cf80ca30528e6c06b00d217b42cd51cb842e1f7a8e4c1d10f85471e1728f28a38b0b9c3e45077817a02b483b51c38456379a8e0c06900ce0a0c16651bf8a6a16628dec0170046083a8ddc6b50e7a0d540028072a373170c2e28592a36f3cbc18251b58c7618fc10151b3937a12344eb51b1803e00940158031235f3b3c22c51ad879246ae18a83a6a353199434a51a783f608828d2c4ab0305468e0d480f3025d46861918640a33f056c09e519d84a208628cdc10108e2050a8ccc1af025d465686486768e371c6c3218a9f13861c6c321843b09e2465444a519787f216fc19183a8a32b13c485cc4af08fd2a7e2788521086642e423d49c39386130426289b293872c9426789d08e37191c324864316f246545ae84eb0d2e1a4c17285cf0bee2a7c5bf871b086a2c5c26789c28e3718bc31684b7096a05e41c482e10e3616e28cac649098a270a8c9c13d05a146461c485b8a31f01a41118029018d46363d0876d0a95462e2f691898cc21a4a8c3c6470ce1461621991838cd61902802c383200a0e1a8c0c52f0a95444629b902b2222171a8bfc39f07a53f6e29a8fdaa2fb19ac23d517b8ba214cc2dc5179866e0d1c0194fe380363f8a8bbc209049945d61778304a2e7014c04d51718ee61c04116516f9c06386c2db8e24a2171dbc3c74feb9a8e381c1528e449fb7168c2ad4f438cc23d0a798c2e50d293cae10485509b0332241238d809b7710542944d79811602146bc4db98b9e1a2a6c4c5e50c4933666728cd9032631aa6bcc41507a1336e26884c510a532b63338fda992f338c0c98c6299170bc417d4c87848e32b2418c08b010a106c1e847f98a5e15323dfc08b010e13ac25c4783810a021c0be808f190d12f604580870979195e32b8f2a8e3b14bc11b838d0b7912f621a84ba82f71e0c0bd87bf004e02d409d8143016e0bdc41884bd0ff20b6440745758aea190225ecffd101e09f40458087097a1c74170817d1fd6226225ec0870f7a12f444c817d1b1112f604580870876213425e88bf09a63cca418c027016a04ec0a187f510623ff43fcc16302be1fe23c1c17b0f7e009c05a813b0286442c17388308e371e0c38d484d8116021c21d84f90979205e045808920991fe60428087109a36ea0bdc0b5004e050c413817b102e1fe2426cdb919ce065c64b47f98f7e200c411864b04fa048c05b80b5010a0bdc17387f9055636e417088358e321c4240bc0b5004e050c0bd90e90f7e02dc042808705ee21343fa817d102e418c41a82eb19b6322c0cc8d791ff2362240bc0b50156078c40b484d85ce048c426817d010a021c66d8c8b03321fe278fcf1f0f6d36ee6dd8d78902f1fd440b817d010a021c7988cde8d571aac3d44f319afa0664647417b816a02dc17b817a907f13c4291417b816a009c09d811d016a009c0a18827107e1bdc09d815f02f613143fa417b82f6213626087fe82f7209c0bd483f8dee009c05a813b02be050c411817b1005209e04580871fd5205e40e8493104d1fe6325827d05ce3cc23dfc7f9102e1efa41dc0b7015609d240bc027016a04ec0af8163102e050c05b8085010e0bdc41d81d1107e418c42682ef1b7236ee66d8199191536e60c8819318d920ee0428087099620fc831884d05de20ea64dc197193536de2d382789077325c6bc819719cd1efe40b8027016a04ec0a180b705ee022c0428087107645bc0bd87bf087612f417784f9109920ee40b80b5004e050c05b82f70156021404386f703c6418c42682ef1b1232d40cb8d0282f7) (ReplayFast.packedGroup 6 0x289c1778b28a4fb12244dd527b89122d9a93cc26f0c5148a6914847ca4ef198c320527581660eba939c1d1039a2502938c6670b3949be1d783ed07a948d6173923488331064063526d9f4a19c2935c13708f949a632882ef0d15499e19183aea4cb198429a859ca4bf0fe4134925ea4c719842ce526186460c542ad525f847e00c41d750b38c8e42cc8bd4eab9d561eda92ec33f1fb5496e0de818ea4b31e8433952578c9a175c34452559692175c5a052538ba6176c5a152519df61902927c43f0c81493621f813921e9492e26b87b0a4933d443395247a2322aba922c0c103c91e1e2e88b468c6714cc31947818f0e1e042de524388020f52920c5a90b2948fe20a8520a47b3b4c6e6523b867e158291cc5d31e9948de20c834107a948d686486749f33105c2d6833f07013aae3ab87689b9b175c8ae4dcb836a031a68ac6451db933b632c8696922f123448b47b585e23e643da868a99d333a428a851d1b9a113c6764ce999d23aac28b8dca99d3113c68a851719d142460e29090a1130554844470383561c0a90fc043243d1a961f386a4a377034c8dd4c87990e37a28b3c3f122cd373e1ee8dcea257071c895479983621e62841c3fd21051eae06987aa81af021406b469d80c21a728d2c1ad2349458e1f49162a04f033c813515b84c2456a830c0cf20c11e7606a879c89cb06cc272479b84aa1e6a3cbc1530f2d481e02c9206a3f70f648fd51f9838247e2919c1c11ad1477e01f91de9f5b098c7d6519f836e467a54fc663153d48c61778f32a00f06ec803505581c241523cac05f0f2948be1338f10831307040c44edf84ca3b7a916c0c5075137be1ff8269018d30ce6f7822b186548ae0f88220a45345f437b522785ca46a2912c2092231488e12f8226a4431db437e521f889e043a361c6c30002003489f521d83e20892859d0b30ce1486e31f82cc86b30c2c1ac521981ba026290bc3f904d2170c304519d83de467290ac663087613e423d521389f2225264dc4c1193535f67448e930b6e390264dc4cf099a265a647cc8f193635f2908c6530c92193c5e8491992321314463520f81d20394293520d8cd214d42c9510b81c209e276bc46d1dad3bf6885861481af019406b8efca4171474204509b81ae426a904c04901ea057409052078ab248160f9820ea40710d425b5201838243828ffc641063247f62a080329e9719147a551fb861a0ecc1c74f1783f23c5a80ac1bf04ce40528f0d1e11c1541d617e907505ed47e61fb84b10a111b4607e8f8c8c0f150c1ce85c682230d3c22380730da20442302c605018a181a8fbc5d70d161edc3898779055218c42b751f584be088a8f9c0530129434e1df8041019e0f6c18590d3206a1ce47bd872f0e9e0cbc24a8404a1a70efc02080cf0916123c19790d3080947c6245848f09222cca352c07f00c611840d686a520694636323852d231a19ca8f7d1ef10d2123443151ef8926122444051ed8fb201ac033848709261f4c3f4847d09a6221a7a5cf4b0d1147ae3538676a3d311143204c8f8332064464751e7a26e22028f2c6370c7e0b428f1c1b108ce04a28f0c22b1bd9477e0cc91de8d3b02040f7869ca3bf033404851d18c6e115a611c03f019a308a8e7c63b08b5430626990c0a39b14d42ad51cb8f4e19da8b0c4e10ece1b8a852c2371d99121603580670c7618d424250a18c9219c284bc0bd01760bda3d8c7b10ed140a632c867a9d8302f405682789d63170c11f4e8d8e7a3dec7828f7f001204a2737c5350ab938c631d8635090136be05e80ad04e135ee29a85609ad312c47a24c998a5a152a2cdc6671ad1165e2cd86350b2d308e0cc8c22991b32346bd8197193132360cc8191191935b632286889ab30e7c2e34d2f8cc24732690c2eb1e753166187838e987306a48b04c358cc635a2611c09120520432607c69105a1301632c867c97e742940484887988a02ec5f980ad03ca30144438c0f187219ec05e80ad00ce16c42d48279184635340a68dae984702b405e827900d2304c7074c0f988a02ec5f980ad03ca3014443806900ce35b47188dd7029a3b1c2d48c12980b221c05e80ad00ca316461c867b0b6209e461b4bf397e6221c16c8e8c97e70b648f0488780ce019444382d903ce05d2443cbf3180a221c622840100d601946078c3502a2308c6094c458cbe0b548e04c35817602b40f280bd00ce34bc6928c391e4209e2607c51d02b21f62602cbf3110e100405d80ad00d6019c0328c0f05b20b540f28c0517de14746138c238b520e12607c06523c23112602cbf3110e02ec056806503ca30143ec851d18120b5460985a9239d301605d80ad03ca221c20080bd00d601940a783850b6209e46034bf3910e100405d80ad00d601a40338065181e0b640f283850b62308c61a8bf3029e301261ac06900ce05440ac8d22984702b405e82790176079403487d90a3a366a607c06923c238825fdc30b2141221e44382d917f52ffe1158c3697f702ec05681e517fe30e433d8887017a2fec6078f210b5e16a413c87e50fba1f7c30c878d0eda446411587d900d247246cd4c0f981e30e433d80bd00d2019461a8d2118463ec460e4d2185aa3562607c7d9017602b40f2806905aa303c8e48da2981f02f40568c131e4a09e42d48e7097f702ec05681e5110e019c03282d517f630946078bfd18aa))) (q (q (ReplayFast.packedGroup 6 0x4c92908d21125a550160f88f3ca8070a0c89154018bd64fcc31453ff846e09229fec4e71129476e6fd8cbf048e3902672cce51812476c5f245b9877616e29fdc33b23614fe62f285c89c774eec3134bfd81162ff2658ce3b1962091c6f953f7815602dc13853f584ba09028c1c43b23054f9e06293e6a7e7097413185c8a7e314dc94785e522a217229f7c25d04794fb611b82dea7d706f409e53e980b2156a6c4c59f1b11412e9dd904aa7cf02cc13850278082409a669c1bd01fa04ea5fec31500652fae5fe8ceb17d6053466953e581de04a2696c217054d2ff69f18bfd02a634b29f1c147029230429f0c267047d4f7e19083a6a7bb0b3416481c302794cc69e8924f26614dce0579372a7b7173c2e45387a4224e1a9ecc1371e7a43cc9ebc26b044530e62338c38958f2b1c1738a72a7ab0bac18253d38a6e436c2e681f3277d4f461419182a79f0e6c1e651c3a38634229e6c669277219029e5d3bd0c814f261758a90a78f0b349e2c1010c814f0e05880af05f94f069dc82c8a49f19ac92753bf8b9a17ac11e53bd850a0a1c01953b985124ee21e5c05307954eee05880b30c1d4ee61458032a76f09b41114b5f89b22d7a9dac66b087e0a2c32053b389a63aaa79ec66b1e794ec631f82c894070bac1778a02a387470c6af53af85d60b7a9d6c2e7120d470e0a48c4e985b381c8e18c2ca757034c361c0630d854ea617782eb14214e9e51a8ecd152503e607c80fb0c8116862d0865b0b314e960dc82fca74729c41738ac4a74303fc240470383de1c0a9cfc2eb1b994b4e3238b7c9d573aac6b652c9a5924b4a9cec017004a0194035834f06fd4e6e22083a8a733097413a53978c8a4e562259148a72710040e48528a71f0fec1c250a7a71e122424b893092471244491439587a2429c1ca8f00a5c74b8c22e53918ba60bbc17d538f962a1244490505b8902416c23d538d870a4a047b2538b8c6e11529c4cf8b06fd4e1e3268b7aa70b14bc2dc538388420e129c0c26105fd4dfe3348594a6fb0bbc181537b8ba6450c86a5379864a46329bbc65f1e414dd69a3824ca6e702cc286442f885e10c458c5371883a1034063536f928212445b1536d891a1264496536b891a2c428fec53f23f93f9e19e8fe6a6d34bb401947178c964d9a234c64f024a48c438b8468a6cf14bc96351cba39615329b2c6490c9628da9b1c48d093224a29b0c059203d4d7e0a282daa6bb1c24391535b8bda462c312903f0c45472e3b891caa6b31e3430a535784123b6e76d8676a6ab19c476dcedb0ff14d4e24b848912554d463b987011d954ae617785d325714d3e054876309c14d3677e87f8a38f1dcc3b687290f1a0c0c8e38614a69719747905349829235325aec4d709b22d729a3c70d0ee548869108232a68b186499a8302a687085c2b7439789fa0e5c25c436389fe0d8c23e534187ee141299fc3f923420eba20cc40b08314cf60188444a6770c741b353398166142a99bc5af20514cd63548726a667134c9545331887a3b8a997c5af1fe54cb63308694a657030c21451c78b9e471a994c43d24ed3d1e1c48f46a64f175c97f5141a2821862992c43d0c8142f61c490bca64745e42ad53218ba649a298fc3f707514c763d3877b0add4c6e29a8b1ca63317cc2098622a62f09b411052c586ca0e12943c5350abd2c761b2928695974b1456584c9097e2b22565cacb09862c72890c53522414c562698688a3ef19448fb531387e20e5c1e65311883e0f42987c6450c96191c534530d8a6617442dd530b927a123c5af5309886649da750c0b30a09370e6e18ea10a3a371a6e1c5170a2a370a74fcdc51d3e1464752526fa4de0f4a7aec10d1eba075a983c31507514c162e98d6ca60718dc33d5301a3aa1a2a97fd1430ed14bf693482ef23a94bee26c848d1e954be67c78380a5ef0c8c2ad52f58cc247fa979c4cb0992267a978c31507594bbe26584bf139d4bb633492eb8a821902974c4db09ae2daa973d2e7171e13144ef52e7897e132c4e952e58c7618dc10e859ca5c70c948a452e19db619c296fc5350b3e156a96ec6450c8e2c0a96dc6670c814b6696c89a30992277a96cc4d109962be2578caf10992132c4cd4af195e213444eb52d7a5ae2bec26889e0a5af132426589a4a5ab10d402c805508b54b4e59484c315ad4b4696884bf098a26aa968cb1d099626a2967c6a70ce545268a49180a59b10bc2168b5ea597133c96552998982133457243aba5320eaa965c4c1098e2722964c4c1099a2bba3b7c76f0e491a262ed864d0d114b1e1048edca58b130426684c715c54b0e2108626a58316c434152bf898e25ba95ec77b0ad94aee29686471db93ea67d4862aa57347549344faf9f5e18aa95bc66905994ad621d917ca567106c29252b18836188a957c66706ca11ea956c4170b4e188a796c4171e594aae0e68308a553196434952a78c8e19ca952d29907514a8e028809aa3430c848d052a18912124c5b15299818a02cc94c529f8a66176c2dc529d81d209c294dc4210c454a66138928aa52f16b42ae5295a52a4a5c4c984c913554a5e26584d115954a5626684c7099e2662949c051012d2b564da84d115a94a461f68520a51f14d42cf855ca51b0744936528b87da0fe4314528987da0ea2943c6670b254a1618d83f507514a0e2ed915ca5030df40268384a4ff) (ReplayFast.packedGroup 6 0x516e4b7821713b151660fc82650441515e915804b01623d927e9cfd3044e0404060813aa7d703f49f5545581be0792a29c3f506360d9aa28c3c1049947568ea8dcca89f07540e888c8a89b51344f081cd129551360ea81d111b1157e94584bb096e157c18a931ea8970fac2f15449873e12eaa23c4eb096d057e0af944581ea04faa21c26d044d51060e18140a52313a494884b49ae735cc294543d826e05d2a08c3d9080d501632e8680a7b314d4998928ea7570b4c141940520394cce08e8458a51718ec25b84bb06464c7a932c3f7074d47be55682f114a117a694585e90b8d479e3bd87b8a28710fc24051298ba64bfa82fc05917f9407616993d89e6715ac7424f1f8ca23c7c7994fd383f60892729c03901e206440688181282201ca713c1b108c64f926d8c3e7206936ae1ed8465206935ce0718065038e3f4a69ec0df0a5134d61f0830f06a9322e1dc905e8403090411e82010b8d30f607e9232984f00e489448ab83624072453c30b114b113c19746b9a3be1ae43ca48a39b6236ac2338d24914314dc2e4489f8bce1892447c5e70b91221e0a68d3491031ad4039486980d6019c23e881e902b0bac40a48558cd61994447483d8b860ea2412d18d0fb91f6613e82a88eef10041bf45b9868643ea2b4c71905bd159e0a481471829121624288a7188a15a424288a70b6219ec4128569090a229c9a58881110e02f405d806b00d2019c32c865b11560bfc61382ef1c4e119c69e450984fa0b9c15444858eee22842b484850b5a227c2968647258d12163bb88a10c8e49642b484850efe1ddc45080bd015a01ac034801704e23f5c42a8097288238447328cb30b9e179c2b385b9114512163b6877711421214912889e890b1f643bb88a10c8e19cc3cf8ed31156121489b88ab017e02ec26985090f6210ec17793d11049121629b8485262a228a3ecc7771142191c339879f1da622ac2b480bf017a01ac0338881107a227c3ec85371146183c2ed86891ae6119c75c483d8eda1ddc91288a08fb301ac03290fb1f320d0c42a84cd10d11dde2b4806b00d2169c2cb8d2f0b9e22ac17d82e50eee2094645883c8eef01ac03480670cd2502431e82d08ad31f643bb8569017e02f40358069114a229c32d85990a7a40a430548a5987a20948a188a4987b1f644528e53113e1ddc2b485cf00d601a46229409114e14f44518c3d28751f663bb85690b9e22942bd85a9114e479c41291c105a61f64a1d8491092e22042cd8868a3cf22943bb85a9114e450e2b485cf0c96384a729c7770b461ddc2d088a70a6a15a42e788a500d601a42cc866125fe22aa2d0c53500d601a42d047778ad202fc05e860d1ca6229c3bb9337113d1dde4508e53114e15a462288250caa309c2e7852d0ade1ddc730c76d2449394e45288a10ad2173c3238e13a28619ca3c8c7910f7135268e785608ad3229405e80ad04f215a46a48e1311553526034806b0b2e16a445387690f3e4bfc76985d31146352429e88250cd21672709c06900d615a493292630a7a228c44f8597114a16a44538c3d1ca650f44124c3d8c7602fc056806b00ce019471891ef11021c54324842922920c941bf4569914a02b405e8279017e02ec035806900ce2284a208569184e085470988a70b66191c33987a70f3e1ea43548ed30e52398461e88ab0cca0c0c172869b05a218fc24091ef0a0a0d0c8894c3d80d6019c03292570bae37347338d53187a185c0d7846707ce05449d54e1380d6019c44384d3255222ac2eb8e671aa6119c8f345699142229405680bd04f201a470985d7115615a44539333110d15a645088a5015a02f413c80691c26174445185d7115601ac705856900ce34e4a2080bf004a19bca2185b30ce6119486d85370f4e220437f913709f208b41d382052475510e45080ad017a09e40348e0f1cc301aca218e608f7700f43dd54438ad639caa20c06b00d239d4732856b1c21394e33b879f1da602b405e82790a9219bc03482a30e2e228c6a48c270b6638426a4c2a3017a02ec035806900ce14f49389263110222ac17f82ef2462394c2338d48a87b01ac03480670cd250f42ce863d05a20b948f5543f8e520c0aa1ec5cf2877450c33b52d18b1e4eda8ddc3db237544fe0a3913ea5974b2c968525f8b86497a06bc1c701ad467e07a919e9da3197c768514f8062453a088c03902213f1e0a58fc69edf017c7b74e8d80be3a32731c22b1cc544fe0d193e48f1705348dd8f050f160044001913e99db1964349826f19d9450633086030d293e968a0867294973e945258522a873462c2f68f430b3e40fc3125437a6b63d0aa1ac11d08ad50ce32c91029f4b3e945259126a86306e48044a4b89d6292c2628974a24f1a4c34b826f224d3e963308a630cb229ac0e48fa5254d43268648672a19b17cc866542f84c64552a16c4eb0a493ebe7d786229887341462181491aad50ae05880b30c1550a606080c30c15509e2e48edf0b395096042808b07a5508e043808b0975508609c8e30a83f04e4166541da772493aa0dc131059950661738302a82f18dc31c8106a82b13042668852a82718f431a82caa8231b9c35853878c8a4e1aa07c58d0c8150362698522a8170bac46d54098cd21662a03c43508723d12922c0b124894ba60da8f4496bf4ba45af8b8e987f38541158c3ea64b14ec94b52d38cd6)) (q (ReplayFast.packedGroup 6 0x332a640cd33048e3202a91c4790c815486335847e9a23548468883b918e954861df83b318e5547e0a6812ca5a30ff4968858f00620d9aa8ec1a308ca04b2905c3db241553ce04094f2aa3713d4837551980b20d3aa8bc74d0e8a0e42a08c3b32821545606984091f7601ca7cecf9d080d544e3638e8d2a2300441aa550f9bf6388c1158c46aa1b0764293550b83b2148aa84c2eb05de281aa83c25f04e1541651a82e715252a8e55182e7148553de9f985eb0c4953d60cd9176991f0bac5054acf899e1344567485b991e216a96dc5350bda1984a7a85929e4f10cc96d4cdb86d2156a654c7291f3d221619f856290db0b4c872486590ca1224249888490cb2194246886c992b19d47938ecc990b08dc423c08b010a0224043808f195232141c6817d108d323e20b94f69127022c042841707a1200e6478c948ff7336c449808b100621442618fe70ff5336e25e885199b6133c26884cb10a220c44364cdb8ffe133426387fb10622012449c4cb098a336c4188892aa070d24a124857868641c2429d50310ae12fc4295503898613244495415a82a219c2618850aa0308dc42554ff823a43baa7ec32520e153ee08e90e8a9f3182434954f78116021419f83cea9eb4b7c1b48622a9e7094c7b7503b848e33c26bac5ed2535338e11b86ac99af40ec2e54c97992e335a649cc931aea065c67154f1867e5092614d38303c52f6e6148bdb048e305aa77c0cf076a101aa76c08b01121732a75c19303ad53a67bd8356a9cf1d04a3d549d8cc214f4a4e54e5816e02d417e54e3882e0cfc2d683d50ac63d5c7eb51cf8692473c87152eb8cc24baaa70d4e1130a131c4bf54e18996133c54354df805e1104a30c4bb28c212d2970d2e1230153764da84c713bd536e26584c713592a1654284c5098225fa542c983099e2a12a6cd4d9154a132c4c154d9898a12fc4c254d793aa132c5c854d5899213444c254d38112022c81552efa5de276c2628b8aa00713e480154d184de172280dc3f92035533e077812aa99b1cdc3ac54cb85c6250a7e4cfc91a6953267a892a6a98f1cdc3964ee787b63b9c69a4bf3819e34d41da8bf2a98b1aec04854c3835e4f92a60c0d31f6d52fe0ec94bd89e6148a864c64b219113fe27f906ea977109ca5654b9965a126448f54b78926125c4a154b5a3de2ebaa59c3fd070952c6a178622a95f108ca56c1db0a51229e02188a6a9570d9493854a98a7a17229a1c6552685529ea2192230c49526e29e93478bee1722920c0f724651f6e0e3850485c7526c4a082e30bee4d1c4a242e385c61f6ca4d89410cc2082447d9241180a2512920c53d0b92516492042e38fb60b6c17147dba936250410487db128e526c4a082e30cc20b544a494a70a5e1fe49a68edd0ee6173c3248701125608b410883650b3a38c415b8694a94f1f6c4a3949b128219842b28685128a14f42fb94a70ee61dc438087a7045a19cc10886490b3a0d9449554a78aa2153431686730f4e1bfc3548233045a185430c80d31f6e09641ef86af0e86178a9a3c8fb0412301611b87f9268e0922171c2e3129216a460254a384121fe2225c26b234d0ede17a813c86430c8425683ae85c70b8c4a283b7089623927c3c0f90065112e29e8661050619042fb90a30d2a1a4c17a9493095a24e428291850982246a1dbc2e3128a17dc29e85c90c9608d433987a10e323b3447d42e3a946526c4a0852f11f608dc22583b70c5e192449582e30ed608242a642e39f0e1df4171444b864a112c48d91131272131446643b7864a526c4a0852f0fb6251c33887a10f4e1dfc35485bd07120edc48583cd294b100430c42e3846e0b8c2de81790952484c49c54a3a93625048c0876b0efa14bc47d82370b7a0e2446684c5099e24e448d94a1886a115ca4fc4bb240212d2798c3030b9e3cc2a4ec5f70b2550de027809a8b4b1694a1b47db890a1f6c2d39436a937497499b890b29360b6c14191210986133449c84351235526e2d184850fb650e4a4cc2731c99525e1a48454a83b507401954398bda167ca1c8622a85f0ffca1754958cc6140434b549387fe0fdc85154918cc217dc2ca548f88764f7a3ecc2170fb1384661d8e11045637d26b8c1a9035a35c2a46c433291719ac09b8480a913135c6b64f5d81de068c7ae5487a1d2015c22a548585e209f416f53f98ba616ea6bbc64b0ce5182e1ff860a991314f49fc4b7b96f635dc64454838c3a485aa40c0f701f612daa3fc41b079951f62f290a296f70664644495996f625642458b44a76318dc9d8512f83e20b04897513f88ca44faa3dc1a501aa1b32a3cc6050c120ffc34b51dd84d208fa284c655042e1422356cecd05ce1ab275fd1d322e938b629080e70a45337e7168eaf0ad63afa64acc7719be064c6754c89992a06446444d77832e35da305c26f0c1530668ee8159029a355a5f8cbf102b205346a64bf198322fd2443cbf102b2221a60cc14f186d2fc660c814f17e151de1138223057607eaa3ac0f3025151ce0ff823ca8e30fdc25891aaa8df0fdc8d5546d9a3a119c687546b83fe3c62a34c4650939519e18783e106ad51960808142a8c70fb498342e184fa0b82a30c1c1030d517e0e2814099870f7c1f48cc2a8bb244c5708125144139e61bb85288e6b38641528e788d831cd4360502593b207544684e9f81aa40926e1cdc31d3d) (q (ReplayFast.packedGroup 6 0x3444ab685b7061a545a3a6c03106ce514ca9f83d707f631cc63e8c790e9a31940fc8c670b6e31ec1b9836b18ee2f6463791450a2a0c34a8b87a48e9b0fec63c83d718f60dcc1b58c7717b231bc8a28515061a1e943a6822b0e8a318c1c881f30b6e319a0f4c5cf03d200b4aa685650a821e4c151828925da19a410e84710b2a319409e837304b208640a28bd90de61abc1b78c752aae557a3c9c02d2a9a0d940a145d98b6631ea271c3df07d20f9463a8c7118e6022c3c9444b835e017caab814d0bb21a9435786b30e6e1b64a8f812708be002400884e318fa4b4463883db0f124f042b2844a8d4b555c03945d9835e017caab8001000a000c01d812718c61b8c36e916b0e8215943c48c710b1e31f4271c3df04b63dfa1abc06118ce0204357878518d6063e63681af18ba06943d740458a32069c63883db031e15942b58c6522d631dc63184e3008a175c3ce418f8a32069c0e484d318e20c2c1ed9557080255341ab873d1ef61d8c3a7879d18f631dc293846109c613842ec84a51efa1a944418c5f031e11f23bbcc6f18e20c2c1ed80630116555caa683f72ade31f4ab88c610eee0194070952f1f863dc41308c6518ce31b42b581a529d24f02ab8c4010e7e0dfaab7c3f708025534131952f06fd55b6aab840118e634441ec84049f27098c7c9556ba782319aab4c0d102b201caab3c5cf06a2455c2cb4f7daaae018c39f837918c231bc0d38f7c9d1b3a341aa55658d424672ab1cfb718dd55862318c76aabf3edc1b58c6eaaaf034c06a9556aabb31bc1b58c7aaab701cc0028356aab314f42e185949d633ac4639555798c21cfc5ec4fcd9f9a31b2aaac583044555261f39548aaa7454463355518dc61d041ad554f829e31daaa6c0af018209c463444e388c236c4271954b8ec61cf2aa4c46706b5551e0068c6706ba15948b6554585460882aa1c58318f5549ea938c74864317241905541a13e3172a9fc3fd06cd54f612d8c6918fa03a41f98fc2aa730354a8e920b0ea61b8aa83c0e12a0d1a7e110802d027d07b603482bf0c820c640808ecf08890116022830b01aa0f6c031874f0ea63dec6d5903506ae317422f84610aca31e48b681c518ce02040f682550d3e1b34076953902853eb618783568e7f31ec1b98c710e7e31f47d68c689f5709bc7d54ec985ba060a007c1af00be0a940058f7f1f121bd40078218801700240058ec8aa77093c12f826118ca31b40f782a504321b7c8d155398346069462e82c118d94f162bf8c7aa24b03fc9e2469d81c22f640748c75015e0f641ed83dd07be31cc6388c7918fa11d4a2991250d393d7e7af951eaa6f11d463c5529aa5231d2a9ac37318f554ce0458c7318f60dec63a8373210231c2a98c5650c1a187463d552f80ca0384063552d98c204d40a2805d00da03240bb82b9056e31946368257034a1e1400095150c2209caa95c0e918ea039463080c9016602bc63791451f6e1abc35b872b0ea647ec20284a50a1e14642828c78a823061c62f53c18102094c7bf4135826a54ac0b18c6a826b4f0409a8c74a783059409b806707b60f641ef8c7118e631f4045831b28a65044334858f00ea4f02a95c13707ae05dc15e82b3026a31d463d83db07be31c463e857d267504d609a952781d231a209ac13500ce549c638952986de31eaa93c3d707c20fa46398c7d0116031ca31c26318d1504604583dd07be31e463e8077207944961158c6b0572319288fc3192249420663480d5061e0f6403280e106f245148408c79282206940d181a118da317462f808718ee40f481b8c7d0e9e3dec69a835708be15ac88f82c118c950461bc8c6f01c20354187806307b2020ca3183571ef61d3c7bf9411049e3ecaa31c379228a038463b80d5061e018c1ec8083206e1d343a587450f0a0e4412785df1f5631f2895c1c5027942061bc914501aa0f6428c84050e9e3dec69a905588c231da39fd46318ba31a482a837918de0fa489590350e7e1a8406f8f0d1eca318c00e908104be088c2d38ee8a103319412c856b03d60864152908118d9518e0b081b720f631a28cdc6871b9d44ae22f909f18ba06dc7e7509f88ca31da82ac16d18d5408615c8c6aa02b0fdc1904ff9826a0b2a7e6c2b518d5334e1518c6704f6317a661c3c528c51b463688c6a8f3704049e6469d8286466c07f858a889745b4633406f833e01bc6308ff902c603f40a08c5f03563e9c636406f8342069c0d28c5f18f231b488f846f08ee01bc2258c6480df447c23a901518ce31c4669816517b2117c0a2806f202631f2037c06f22c6001484f406f87d215ac040825900ce01841ab822b0e721cfc7bd874118d2318c35086b70f360a8c0378f7f198605140b18bfb00e6318463780350342069c0d28c5f18f231b404380fd223e11dc23781f522560c64019406f81a201bc630869d01da3fe2661ccd318be06843d7d02118c115ee63d837918de0dcc1bd8c71198615ac18587af06f231bc040825900c215ac3cd83e906160a8c7e68c6118d64154636837b06ae539c63a45758af615d26cbc0c7219a41bc1f8862899b3147428a8d9696f72dec66c540b85d62a2255fcabf05ce29a29d6ca6105ce2aea504c2ef05d62822647c2ef191d11ce236847303f54ea69d68d27a81623c2604cdbd181205446934ac7a7522b1aa92c67514c1332e0a8815702b2) (ReplayFast.packedGroup 6 0x12a20c1c02f07d60d9c038953517b244f4aab845f18ba03b40948f050d6a060a1f5c07118ba220c07683d707f60fd41f78c7918e631d40d880832aae0fac36380a9815231721f5c07118ba0fecab08c78800301c462e888301da00041eb83fb07ea0fbc63c8c7318ea06c404195572ac23e220c1cfb72ab90006a9a8bd903063c1435a83eb18d2028c00043eb80e231ec1b5913d2ac5060e0c180a5000231a20c1c07118ba03b409380a9815244f45ec40a98e7e553c630400180e2317402f888301da00bc000825f04c209746328c6d18ce06bc04080a90b223dfa07fc6df233900060388c5d110603b401080272a9a031ca9780c901ca2f64630814d0346049c7b78f050002220207ec25f005a5512054c6dd0dea04bc807919c80e302a4038946318f901c62c580a901fa317c03f810101fe220c634825f030601c463d83eb0b0231c21f5cc6500c20fa436295572ace31d2038c183015231a412f8c6500c203f462f826118da097463382dd0b1601fc44183eb0d8a1784638856b0af631ac5ec80d100e231840b188fe8bc302a4634825f18ca01842c580fd18be01fc441818307d61b142c8d5572a51060e07e8c5f015231a41308c6d04ba319c16e825f18ca07bc2c580c5110603b40178f830dce08e40c185b50b6e12941d78c728b1702a406280fd18be008401381a1035612a663086d118d911e615b8c6a815302a46368c6b209e31a2213c2b700dd07ae7d985e081531644632806101fa317c03f888301da00b40d581eb09ca02a4375842707ae0ff41ff83f90d9a31c463c8c730e9212ac8d2830f05ba1c141c9442783d6040407f84270aea31ea213c0270042553406380a90dd607ac27280fd18be06ac2c88c65020203fc076802f005a109c23c84a918e61d9411f8f0118ce129476444a9805e07ac23c858b18e2139407e8c5f00fe220c0d5859118ca018407f8101004e0084aa680c7084e1b343a480a90dd603b4016830f0e0608fc63382dd0952060a381c0612a9a16d41c984a50f5e19042e087028f5f1a3c23b850c88f307ac27280fd18be01fc44181ab0b223194030802f01fe040401380212a9a031c21386cd0e9202a437580ed005a31e43d78c730956469416e8c67047e17042da864107260c3c63884792a7d1ebe62f8765096e0eba3b2c0610b6a170c381c70318cd109e2138c7907ce0f8c6388c732a7e1ebca914427aa9a162c63883db18ea109c1f08c72884f373c20f8427263e465c2f3864108ee142a2c5c4752a7d02a60f584e501fa317c0d5859118ca018403f810101fe220c054876518f23c3c1ed83d918e231cc23a858b28a53c3e0f580fd18be06ac03f88830b22319403084e50152009c010954d0eca31e463a8fd518d1373e304860d0b7e1a3c320476587ba0f9ca948c7089cb0084013954d0192555c06383f318e907ae07e8c5f0b22319401080272a9a31f40f580c92aae031c63a83ef07e20fb46388c7918e612ac82a84e48e0b16d411f8c6689cb4594aa584e483d731f407e8c5f03561644632806100fe220c89883eb01523dfc3b18f7b03d6117c382916318e11c1622f80fd18be06ac01080272a9a11d463c8c770d0e13946e784a5095631d46398419090507ae07e8c5f00fe220c0d5859118ca01841f586cd0e921b2c3b281eb18f21c142b58c7118f6514c1b78c7306d631d425591fb18dd1c163438883289616d438241eb87d600bc8358c7118d61644632856b00c203f462f807f110606ac7bf86b31ef607aca2f814502ca556c5ec41eb8b2231942b5806101fa317c03f888303561b2c35082a3233a086463381eb18c6454463443eb81fe03f41f583e907ca31e46388c731e1e514a898cc7d0b22319403080fd0042009caa693c50cce1984382913107ae0fac1ef8c7918ea3b6428551318b6a159463e8c5f035601fc44186cb01521d9437585e30d0e31e4a4981ab01da553428684a505d6060a382c0fd18be06ac2c88c6500c201fc44180ed005e00b411f8c6703de0b7438282390b6e31cc89880a90dd6060c63484a527ce0eba9e2cc7d01fa317c0d582e50b223194030807f020203fc44180ed005e006c01686410a7a14d411f8c6703de0b7438282390b6e31cc89880a90dd6060c10784a518c63c041048c790d361a1c55d5131805e0084013954d07ae0f7c1d4841918e91c1603f888301da1c147c186eb0d8a060c1f483e5094a31c47858c728b23408489845898b12164432052d1805a088a898c02d0441220e441824f005a0884441913118fa096c7e6515f825e3c1c69a51319106093c01693c504453df62c3940e9107319412b8c6d04a2319c0168f188f771a4c31a85c68f5f0fe42df915e8f3b06cc03782b718d91d365ec851507ba555c63d836b18de3edc2bb86af0d6e1d843a984e10f4a12941d884828aef01ac28a9557036206b40d381b318ba317c6308c6d010e15dc7db86b70ea655b41fa86d1a2b631a22bbc1450da111ce02e806b0a2a0f74aab954d1efe1e14359874b1f6e1e94ab68145227a0ec4045831b07ea120c252934f08be0d9c23981410aee006c22193cc88e7017428a95572a9a3dfc9a786b308c63edc62e8145027909563a6847318f207f463b851518fa07e4633825501020f7caab836b06e631bc5ec805d0f2644c421d81fb08f2317489e81b10f751e4e1ef840118e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c366871f03de07ac2db82610bc608e41788c6c8aef31ac2bd8c6887af112c6338251008a2f6463584a918ea555c634840706ae017406283d707f60fd41fe8c7918e631f40f5879d036231720f5c5b701021b3438f81ea8897112c63444a9895231a2203c4070953455c63d4407a7ce31c41ab8c7b008a2f64aa68c752aae0f6c2548c731f823dec3a7858b18ce02247e18c650aee18442039145240e08ac631458b895231cc6388c7527ce31ecaa6858b18ca097c6db918e8b170d5c0228bd904a21eac635857ba062063a2bbd54d1d823dc2272d3c10dea4672254d3e72a9a022c7e18c65008a2f64635822b0532318a239c10318c1112e12e827086af31ec8248c7d089631942b58c710896319463d904918fa0964aa6806b06de0dac63a8c6f09523dc41ab8c6718f202042394357aa9a01ac7b88c67008a2f6401e8c752aae31dc2258c650aca0f7c272808b28a6031c23a8261227a0d5c03944e598ea0f7caab804517b255346398d110f260c342db850f0a3a0e44630874703ca1acc0a28fb689530fec1fa8c7918e6020c239c36b18de31dc0228bd90aee11ca225c5652a9a097c9f3918e87d707ec1114045808a31ea161c04d1ec901160228c68801b0f6c0d1814f08ca0b0c00695128587053c16140458e7e3184a9983eb008a31f21f5c37b18ea1cfc630954d2a6a0d74638908118e501161bc8c6f06f631d439f8c6106e631c4022908118f21ddc639435d87f2098ca9742c383461194746425585860ff463d82552aa90b0e0c1954d231d0996aa683fb18d2097c8c781838306488a114d09118f1060e0728c6101d231d4081cc6b05460ae415a8c5d089631b207fc2b505ed03f601d956918c202760728c6880e306bca8940218a6e1582009c1a71d59003e0748f928017002c83b8c688017002caa68c6904c63f52005c08b18e631ec1f0836f18e10006017800118e2004c62f8103020a002c1eb83e907ce0f841ed8c7d18f231cc63a84b1075e0e9c2df86410d1e10548fc400b801631e4007809d01fa004c62f800118e201c462e888301da006c01080272a9a31a47f08c7501fe31840d1878b17b254bc07083f71eca31cc0a280830d8d03fe007800b18f20084634802727ce4552007c0fd01fe31940008c7100e231744418229030631f42b5800f0af631b2114c0c501fa03fc632800b18f20004638807118ba03b404f955718ea31a41f5826304ba04bc63e8c670dc215acab2418381fa03fc632807118ba220c076826f04d231b463381af054a3f2a07fc0ff04be31a207fc0fd000231c40388c5d01da00b4968856506b61cf47828221054646647e640fd800231c40389540813b0084013954d0192555c06383f118e9002e016800b18ca027413595450016319404e826b00e231740d8800118e2119c0098c5f020a040c44180ed005a22ac371874101fa3e240408083001a319c639835d0aca3c5c11485c50586190207ec02d01fd02760058c65005a027407e8c6904be03fe2f08565044503f663680fd000231c4076807118ba027445586e30e821b740058c650362119c0098c5f0206017c441802d1f124f040068c6706ba09942b28183045231f416590f30cca1a1c44840fd800231c4076807118ba027445586e30e821b740058c650362119c02f888301fa3e249e0954681fb004c62f810518d2097ca3b85650bc1027600580fd18c9002e0388c5d00160a9404e8c6c801731a40008c7109ca31f42b580ff00e231740d88467110603b42f0800b1f11027604e8c6118d2000463884e518fa15ac07f84d30026317c0388c5d110603b401080272a9a0a8c635827b05fe319c954808109520324aab80d1018e31d45ec8413221512a60d8846726be1b1a04ecc69000231c42728c7d0ad603fc0388c5d0362119c441954d09520274005800f0546162a254cc69000231c42728c7d0ad603fc0388c5d2a9a164425485e081ff0004638807118ba03b412e826118ce31b415280ff115516460008c7118d201c462e81b108ce220c076954d20fa1b1a272cc6900e231740d8800118e2119c44180ed2a9a098c27281831f1212a615186a0830700b404080831d62319a009cc69002631f42c88c6500e231740d4807f000231c444180ed0042009caa6826309ca060c063952f01ca03a45ec8c6118ea05341ed8c391ede31e415184a88307004c63e807118ba06a403f800118e2017c44183d707f20ffc3668c7318f21d04187846706a9004e6348013000231c42c88c650ad601c462e825d18ce427ca9d4013800231c42c88c650ad601c462e954d0026060c2f086a1854a162e17b8c6c830701c462e859118ca060c1528c6d0026162a0c1c001030631c2009c00118e20fa42c88c650ad601c462e81a900fe017c44182a30bc21b2c36686a10e82004c10c45e1800231c40388c5d01da0084013954d0192555c0638c7507e20fb463c879918e51646016859123ea31a22c8cc7b0b22555c63a8c6904be3ec22c8cc7b0afe03f40008c7118fa060e1f4807118ba01fc0d480ed1106427c7c440fd81fa31a2000c07118ba00040c18c65054a31b4151954d0af60bda2c5d54d05ed15ee1308c688307550c0c144a9854a404c63643eb80e2317401080272a9a0faa0c1c1832a510fae81f80e918da3f0c1528c6483070fac0388c5d0042009c0c181a3035e) (ReplayFast.packedGroup 6 0x191c5d1889d06ca0b2481e847b0c7610cc2cc8b291f5611c21abc283026e0b4c79e90dd0b1e40f423e42d787ae0d5c2f682d708962e2c2e7862d0c2a1e343bf85bb046e2a92225c6010c06192c321844b104620849b284f120c60d9423e847b0386419c21f8ed9084e04ea225c6030c0217b422584f1153e418c1b2924d08fa04dc7c68e2d20ce09e443387d708e3125c725444b8c061804324887d10fe112c34882f51c5a031a225c6430d2e13dc324887d10fe3b6429490ab137219241ca84d115b1109e0ed8526860f0c1c203d3350c290d5e3238b890c8e19241ab43d78c92191c2fb8b8906af2d6454f8b21099e273216bc71b17190ab68f882ad092e126458742cfa96e52e215ec08b07ee454a004c00919650ab68f882ad16d50ace20a83d4855b47c424a8b1884df13545c14265971a2d745d44239847225244928487126909660e0934084ab310c12a8ccf02ae2fda12ac15102962f9211cc23926a6246a11cc493122d08a631b863f059508569db85c88427030411141efaa3652ec06341eb983230220f4c433292d063e1a184590c7643ea0c1c5cf114104d6369810c820742dc2af40ff846e521207ec3771e1a18aa054c39f0b99029e0e68dad1b6a16dc6d340a5812a02c406e8f13047d0276a6e84cf09962cca037c3cd059e0f4a022c63d0c6a0b2201dc26f22b100d607b8f448017349c17793a8801338f41238df4800b181430683f90b99000e1cc90a2800300040018c6504b231a463e8c7b0c3a09ca001c00318c2000405381eb015601145ec954d000a31b4a9e8c6918ea040c01d4003813a07aa000cc69001600040018c71006a31740f580b3016201145ec954d01d203942718c7518c231f41ee83d90012053463c8c7318ca0c6c8098c6d054a31ec2be861d06ce3b9463b816f20c61474472400b8002000c63880a5006a31740f580c9016601145ec82a300160f7c1ec8c7d18e60c6c63480e518c2053463d857d06d60d9c637845f1ebe3eda005d52703d500260018c71008a2f641ee83df18f231f42c7826480070f6c1f483e718ea31f40058c788003000c6328001000b07ac058954d01fe31aa001c001006a31740f580c9008a2f6402e822b18d231ec63180e901ca31d4630814d034600243c28f7f0d5e3dec7db806f18de00140018f6f042e1e241b58c70801300d462e81eb01ca31840d1804517b20534040807f19a60022037c1eb019201140398bd8800300d462e81eb019201145ec805d18da06bc63480e518c205340008c65054a02a2000cc69000231b401dc04517b21e8c631803b03d600d462e80e518c205340748c75035e032402e945918ce4f0435986a4800331b40378c6501fa01fc62f80012a9a061a07ec2a3006a31740d781eb019201145ec805d1efe1b7407e803518ba07ac0228bd9000255341568c610f66504207ecc6903d601145ec80e508e501be151803518ba31b40d781eb019201145ec805d00de02a61158c6318f600243c28f6f0d5e4172004c1eb006a3174064804517b202040048c67024e481c7828c6f0d6a3eda037c0a9006b07ac0228bd918d20394630803502b231da01ac13518ca01bc01a80fd03d631a40728c61019201145ec805d0456318c63582b718da069412b87850102554a01ac1eb18d203a463a803507b60f74a9b8c70826b4084037cc69006a07ac0228bd900de31940c18667026901be0f58c6901ca318401a806f18e211d463c81a701d231d41ee8c770a3a01145ec920f01fa032402e818f06ca294c40482130f09063e0f58c6901ca31840748c75006a01bc6388c7708ea31e407e845f019201145ec805d0e9a31cc10a801280df03f439b81eb18d2039463080e918ea00d422f80c9008a2f6400083db22c634d41ad8c7d18e6159463d948318ce094436181a700de08a209ac0fd0e6e07ac634803508be02c40228bd903061e8c2b28c63234e11c4638869d06b503f663b803503d601145ec8c69026a31940c186670d5e039463080c9015a02ac000815901fa3edc6318c6f0f4607c415f911e826b1abc0f58c6901ca31840748c75006a117c064804517b208ac63d8c6318d631dc0ac8fb718de481c633836b04a231c41ed86c3084e063a01acc69000255340a1803508f231b201ac1eb01ca318401a8c71000255340a1813d026a051415180c9016602c40228bd900ba06940f48c650456318c0f785650ad631f463d861d2a6208e4637952b1f6e31cc35992172ad508e62ac85d905ae3baa0f7c1eb019201145ec822b18c6039463081a500ba2fec6378c7b240e139463341e9800255348108142806b07aca9380012a9a050c09e81eb0166011401a8c7d18d203940bb82bd05664cec2be8c7a806b31a40228bd918ee0004aa6813d028a050c0f580c9016602b405580e518c205dc28e82bd056654b499d831d0d5e07a4019803500e507ae0228bd918d231ec20384a918ea07ac632825f0b0609520f5c4a918ea31a4203806b2a9a0f5c0f583df07b231f463982630116031a0f5cc6918f607ac8248c7c83d731a41ab844b18ce09442548c752aae01145ec805d0aee02047bf86f5233a0a8c366876707ae101c03580012a9a07ac639808b018e098463682a518ba050c22f847518ee466c63c41eb98d20d5c2258c6704a212a463a9557008a2f6402e857701023dfc37a919d0d96)) (q (ReplayFast.packedGroup 6 0x9ac6344ee59d3e3f4203fc07f09560f8c9a74ec98dba31aa75fc3e51f1138b671681dd0a4529ee53d84cb12f93ac626484d113b93ab617382e0966b26dc2658b349d3f0bac173897a9d1b4ff427390b89d073b4c8ae4e5399de159c6984e3da12a3c740c34e278c7a0a2c9914bbb97622ed43448bba9bff1584010928a9b6f502c59f45858cd610ec27c900324261a5c6db82f305ea12d41fc84af0646465c2df818721ea00b42c2854729c618226fec1331c6137d627390c69b9f10ec27c92130cc642e26e6c589059936e634b81bf0d95095e12b82531c05251e4a381d111a936de21d84f92426198c34b92771b6b06fc84a4a0994124eb26d8c5e7200536b6900908d0a4d290e32586451485369e5af8baa822b045408d803298db06846364bd381ce2f4a3a3c1a10e8d003606a800c9b23053ca8e4d7581aa482a2cfc59f25b535ce2cf8d7487370e6ca6f4c7998f23d0a62cc3e118b1109e21184269a8b0f6c81a42df8a1e0b7a363c2c10d8d349e0258fdc86bb022c1ae4d1181d24212305c6910c1533ce29e949099d7032c8324cd38296389a667c4611b61327e342938698e719bc63944ff8cc613fa640c433290d31f6015914e98f70a2c9e34c799a5e4d6a63bd363261531d60a593e298e71914908428985124bb2049c093246d31c68b093e498df0364854425989620962636c0cd29d531ae0d4947498d318dc90d4c67882a319619f83cc98c709ac11347899ea21e22630c2e717f5317e0848cea85531c4c1544c5d89fa41ba621c38720220e1261cc1d116d5309e912876f0611306610e8202981318c415447b9a46244243dc4c078bae1e4492b4bfb84fa195a5fbc64f05d63e7c8e9868c97cb5194817845697b30cd422a4bd78e524df25ead1131986433a5e9c3f300752e2e2d6862a97070d2496f4b6b9d7e48c25acc5a91de52c3e21a92d5203d2a96294837702dd2a5654a8bcd0bb62f4a54ac5d30bae2f22494cbd117ae17445ea4917a11612e2455c5f721450ede33282c9076e0b3244dc33f21f522461cf949f0886048402b804f22fd220e58d8497126d22062e685c704d2183243fd4b10c5521f624080f520b5219e2eb8dcd23ce15ba1f5c2cb059a09ac1f548239c060b7470a48098c6e443a3d9d23d0ed51ebe14193308dfb1bf4391822d0606084474146f984fa1be23d5c4f90f3b10ec86c47998ef24d0a360c041065e1b0404847938a5618b46dc85c88f1702a431d94488f13126486a4777a53a188a3b3c2eb1f351ae66798d99193e34dc6fe8dff076a1ae23b2c1a303ad1d360aa8e9e8e93055480c474782a6394a39fc63d05160a24991471f886a0e7ca4f845a814b14dc054802122fe07cc02880a48e3715fca2147078cc213d430086928e0b54848be8139228d1c0e6408d448deb007401681208dd709ac82046e1816241e236fc0d901311b462d690b68d9b0f9c28b846106aa533424e46cba0121a5a051c7390d620d5405180728d8f070c89946c387da0e9a352c0f1184d1a8606180af0c4210a234ec0ab016a078a340c237261918be141940326d1181e07b92e88c0703642f5c04f012d178e22184411dc517862f386630d2917665af8bba8b8b00c411e824304d2181a2ddc39f209916de6c88c070456366a2ccc02d0036083a2c9c5d71dfa48922c8d3750a99162e28181c71e8515ee2f386948aef3e8433945698bd640ca2afc5af220a1a02271c63b041a0d342b0434b8696116a238c28305a6046415042d78c960b5c23882df148a138c8d444e585060b4c86e44e389c60b7c96544e385be192c5228aa505ca191c5c4864916aa18bc21993d10a7a2e2c18182370ad21c8a16fc47105ae192431786431f6a1a541728a9509c62d5c18187230e320b7c11a88a1046e2d6a271c4e308e20b5c7da86490c9628dc321869505e61a4c27b84f50c5a21fc43e80c709ca12a449444e583b60b4c6b98f4089c711c416b8fb50c922c3423cc4cf137111c616b8645172219142388b9b0c8e2e8c3258a4f0c922d843168479127e12a6104854d23961dcc394870106120564119447986ae087c14182d321ba52fc17e44718c8a191c5d1864916c2190c2d1853506ca164a1abc28305a63cf216bc64505ae0d5c5c843d786ca46fa1abc64b0c8a293c141889d0c8e2e8c3248b611136190c1eb8ba90bca2e9c1ab82d3127e11e459484970cee1e843b6847117364604192832915de0d9420b85a706f911c614193d886af19143238ba30c96293c141889d0c922d8444d864306ae11c45948479886643a4a438455022e47fa1abc283026e0d5c79e81db043a161c0b892d3022611e2238c6450c8619245b0864b149e191c5d183d7175217c42f78283127e125c23893c3113a226c81e9067059a11ce2c7847c88e30a0c164857f1d1d0f5e3258645149e0a0c44e8647174619245b0889b0b9e0f5c29e92d3249e4614594847308e20a0c09b83571e7a076c10e817108f3046401944718c8a192c52782830c922d843238ba30a7a46142388b2888e7192c3228a4f05a611c649f849728750f5e308864b0c8a293c141889d0c8e2e8c3248b611136173ca15942906ae24fc1eb86150f1e1d5c33b84971652112e14d90e887af19143248b610c8e2e8c1b2893f113a226c1eb826d0afe3b649408f6525890f5e3228643113619245b0864b149e) (ReplayFast.packedGroup 6 0x170e2218441006516362d18fdc857b012c7b280b122d2003415dcfdb1fb900361bc800c844300fc0cc8bf283db1a54286412b9936264a06bc1a920f100361bb800d01ae35ac1bb8ddd1d15035e0258fdd044209b491581f1276e161c2c69507001a012c032833701ae02247139179276a41540f68d5081af0d0c19b82212a0e04ac1b6800d01ae0aec6a8804b01563d94013826d245607c49db85651f2a44bc6ee8137057e3df422284a51c8236cc7348e5901aa094c042807b010e0f6c0318fad0e723dec3a28f7f18b20ed466081ab19210aee19b822104da48ac0f893b70b0e541c006804b00ca45e43cd8d508443541c006804b03e201941109077044602dc0588f65041e45e40988d508443541c095836d001a035c726921d0aca07c4110824f1ea60f6c0318fd91bba34c46b38d630106539c7d6412b83e2012c09582bb28b208840628fdd025f0c5409742bb862a07c4025907722da088c062820f025f0cfc45083a882570c54025806503e22ff4045826d24564ee4827833f1fb9035e6b28ddd1d09003614f836d06ee07c400680d70f460884a2b8f53243a09b40a2812b1ba63f64742412b8aca04ac09782bb08ca3404a618dc91fb239f215dcdd91fb23a3a097c3db0dc61d04738846506b504ae68b8ec31d463b1423294c307d2554206bc29f06da0ddc02581f100ca0a8c06b8d171d863acc0a58465299e083c3718337067e1d0469a8ebb01162ff47138f17209e4834450922d0445035e151836d03e2012c03280d723ea45b411193d7276e02dc05880c51eca05141078337067e22848bc83a901da3994097812b024e11940d78ea6825f1b8c3a08e7108ca34d473440d7801a01942b2821f01ae0f6c09786e30e823af4aa4835b08ca376476380df057904be83b85870546003414f804b03e2019409782bb229a051410785ef299e11942e18d8e8bdf170c67042bb99de3764077814b08ca04aa097cf6723460514232914d1bb1035e83b8587043e1594151800d053e0db402581f100ca374c75a8d0f01be3f640a5820f066e0cfc15d85c31b1a17bc0d48f670dc61d4c3a08eaf07b217340778eb502960194097846301ad17be04583f9074e389c82a412f81de3ad40a580650b9a3abc09780d79d6e0ffc06b81bb2156390c0678cc481af035c3058cc50c2253ba097c14b025d170e19b808722f204149e642bb867e0cdc0a586690246022441e8e2722f24f3475782cb020a0f6481e8d8d1ae23adc231812f89561454638400d853e0db41bb804b00ca068c15d8e6d054600348b6856520ee161c09787950dc61b743a086ef0b863ad43a6819920f9170e2b2808907b63af4aa4835b062a170c23293cd202a3b1a097cd1b1a1e0f6c6c884652aa100361bb836d057639b415181c902460a7c0f8804b001a45a42b29077025e3c340a2820f02e20cdc19f8f69221618442f793f10752323468d95391a1d323606a81a301de3c1a097c00d22d20ddc1b682bb1cda41dc2c386690aca0a8c0d181c902460a7c02581f100ca349c19f8283213642047b280ab1efa447c08280ed209e17348428b8b0c1604bc37186dd0e821bbc75e8eb51a1e32343a6412f83461e54a36812ea10b03540d18d01028e3c1e3ca8f071c85420616981709c873af47218e9d1d5e0f64a794ebd87b63af2006c37706da093c12f800c9cdb07c43d18221049e003215dc37705761e8c73642bb86ee0db47598ec308ca0a7c68b913f0dc61d0469a8ebb0392048c025806505763c3473642bb83e22ff4145820f02e2155c19f82bb1e2e413c32088a108864bc283ecf8f19893af61ad8fad08ca3af2006ce651cda00347385077a0ee349a83cc46522bd41de906836d1fb537760b282b928ad11fe6ee8dd30ad636920b1c16308fd419e29481bb0a4141962298efaa0bb43b4210938897a71a5c2918bd30a41416e32f867ea0b3030c1d34eb19dbe3d6416449238912248a57bceb11342132c57b505580d200cc111822108864482827c3f9276e46ac2218f7c9f7b168c906483d87f220f278bd45922da19a48dc8f169f0f110c0834def811237ba772c46318d53a7e7728e9f13213b562d890288ceb19d476a92689ec701940248f8685fb01341a7426b887611fa0dcc1791ec63ef40b082fd04d606e4827863b0c7a18d4a2382cd05f1413e0bc82fd04ce534256acad5207f133c26689a28373037c0dc81e285fb037c0dc81e301be06e403284e9018e1efc17e44e9874613a2520d03f148223bc24488e09483122c24b8a40a07f237c5128491146540ee21a8443024140ce81d800089d313a425c502f86664f3a54acf0718d524a654a89289f8b31647e28d34a043106c31583d101b6403a2c8c2090b21404e23084631ab9403e1e891f307994026200942ca0071084876887f0a413f8633284eb0d2d3f461cf90a29f9b525c31d90e29f970dec1ea4fc382fa3ab2284c2e720b2142241acead106a14227e0c1c103153ede2f292ac9f67169c63c4faba77200cc2a291849cdf168c7374f9385d63cf27afc5210a52134c7af4f8987f20e9a41fc66309e21a5ca18883e9f0707341824f6f90f6133c4084f5f83922daa668cbe702a233427a8cccb02aa2f7e0a78bde9e830bf413092789e7b0c147a887689e3b038c7b241638a46058c0db8e2c9d933b243774f0f89064f7c2404efd8452))) (q (q (ReplayFast.packedGroup 6 0x201c40885a7198920464088806904b02ec056806b00ce0194414481b854a209440d4829985205ba412c655103f019c03286730f521ca440f816f10430724184481f8536079a40dc8150fe20a94035806510ba3e6410b88ad017a02ec03491bd10920bdc10482e71bc520661928f2a902301ac03485a70b2e32cc2e7867510210bfe21082fe8fe30ec422382ff0842166a39ac4c909090bfe0358065070a16b49ce42a583ce1cd415284d310d20bfc33787f0854b0bfc152881f102a20bc3f8c821105a19243f886730f4e1aa4a52806b00ca0dfc267881b067a134440c4821905e01ac0328421070a0dfc2d685a7064a20a48c6882a902b0b640f347e1817e02f403580670d0a175c3068d0c854b0bfc0f3845f054a20cc39a88150f611f5603280670f8f04740b7459b898e121217fc59b090a019c032816f023a0bfa2cdc1e702d2166c242473585b220ba2cdc4bf1042440417fc4c710350a9668d881e83cf01ac0328c45054a079c3e8873505fe0dfc88984150faa130c3e642ff916231140f387e9054a1f442cd87d30c920c941a187dd231a1f7c17f8c9322921f8217fcc4503ce22c43f482a50fa2166c3e987ed05fe47643e3459ba0e2166c42b8325104a1f7a39acc45054a079c3e8806b00ce121439a8433186a44dc71893d10fda134c3e38c390f851cd64588c4503ce1fa424287d3091a192494687c283cf079c5dd811d0e6a3464152886319de20e239acbbb10f604741528ce91036425c39a82e7106d21ee1528d1710f60bfc8ec881a9a330a9445888771a2f04745dd42a591620a945f9c4cf1019079e0f38d16854b31140348067098e0a945f982e5058e47143e34bf3890a21543e984890d4e428242ad13709e2134c3d887ec854b131c242844700d2019c03281750392215441c84891a32355c70f82a5099e1fc241cc06500ce05d40358bf31a4a11f441c88689a4b349440f883985ce20e2692c4d305ca07248318f6f16d620525f9c1c9060a1c943ab86731e7a43245f9886909e220ca68dc4f110d12156032806702ea072403482c723820b9468c8f3d10a9346624490ca9a2f019c03281749a1f069c0eb42ff817a02ec15182ef05fe1cd2622c145017602b40ee806700ca07aa45dc4651c3d1cd603387351aaa119473d48b1988a22c239ac06b00d2019c39a48b19dd602f434185b1015a09e405d806900ce0bfc68786830b5216c405e80bb05fe22c405f860d015a09e445d882b0bae393a45dc6830b6202f405d82ff015a09e41778e44916301a441688bb11620bbc88d4d0f9fd620ca686cd531cce119473947358e6a357267ec0bf017a01ac034865b1a8133be033806918d201ac87b84f123b133a633291c099c310843144cc580d60194249838508421212660c52d263932ce2d38d2e995f100464bc5d10c25324e03580690a7a17dc9314c919ab218ec86c4c8d8576357a641c11d220131c621a833d08b52fce324864b103d2eee032806702e5290e2e385cd04d251ca41ec53b03e215723ecc2f529291aae17387d90d564a9a3cdd10d27091b7636e8c968e1b27244dd84db13c11bee0438dca8dbb324c0cc8191190508be38693fe8423156c10741af81ee35a203ec4ad07ee4f7a006c29f001901c66d98cb30326361a006c6dd243a012c0f8822301623d949eb822f0246003433282c4801b07c436e921d0096088c0588f65041e15240a282a327ae47d411782110f3620f423283e9001a0c2c81a87390e7a1cbc7828331025a06bc67e400d8dba012c0f8822301623d9437d837b0f3620f41f4822f042211940a2824f27ae47d40068f8f195e3974728807d019e01c241ec6dd243a012c0f8822301623d948fa86fb06e60b4c723479b842207c436e93b7243a012c11180b11eca083c2a4814505464f5c8fa822f001a1bec1bd83731cce119441e879b1cbd20f6a67812d035e34323cdc30b0db61b8c3978741066236ac68c46fb83e21b7490e804b044602c47b2820f27ae08bc091800d0df508c633584811c6218fc15e421184221b7490e804b03e2088c05893ab1ec908460f886dd243a012c11180b11eca083c9eb822f0246003437d81f10dba4edc8b6804b041e22848fa8205042201b42d785ad04624edc7394231925231cc33887a70dfe08c23cac64914850af6969941c84730ab411c42bb8576119c2318e9885773a6c2328ea4845f003402582bd045e1e5415d81f10096019490e82230262083c05b90d10ab51e5611782bd0dba48740f893d7001a012c10786fb85a6504c2ad46dd801a012c15d460b889e1b322c6d3d7057f4edc8d4422f83e2163411180c5045e030490e860b0cca19ac15f91f506f6143c2858d4f1a9614546a6460b857e07c42c693d7243a0af4162c2831f710afe11781f10b1a088c06280c1016e4edc9eb921d23ea0af41bd800d0096081410880651f2a05746ee82c5057e04c409b820f21a200cc2d785ef236207b434d8dc31c9633a436e93c916a508be0f8858d0446031406080b7276e4f5c8b6921d057a0dec0258205042201b4032820f0b5e22842aa860b1f2a0b1415f81370bde07b4293869b045e1bec76986dd0bb22eea36ecc730aed182e15e858d243a182c36e81c921011b762c681f123ea351c7ec8d248663113c02183308c1707c42c691f5057a05740b58d468b1b012c2c645ef8c82) (ReplayFast.packedGroup 6 0x5c39f45e3802e178a5ddc01723f91c1600b870496d7005c9e545a5802e1692317c0170c5d07be00b81ee8ad3005c2b448bd802e3dca459c017223d22c600b905e801f005c007403b802e00ea456c0171b2d225e00b93cc9117005c868487b802e50e243bc017219921ce00b942e90df005c5fe47af802e1eba434c0172779218e00b937090bb005c9dc4419802e106242ac01725e9213e00b91789093005c7b84845802e31f2421c01722a9210600b915a9073005c8554837802e40f241ac0171fa920ce00b8ee2818f005c063482f802e3b62019c017006520b600b8ece9057074418447cd802e196427887cc9053150c9944825861218640e49008903f13aca23939b097116ee2f3839f0b76356410086351037099c2bd48158cca1682408c5e71fd21a4c31b86350cca12dc13d888e8b7f179c27584810b7e3fa431b8665111e09eca23480d856e51020bec17d1069201e9fb86248ffb07cc44747ed8c7218f4142857b1e32223a3f4c23f23ba099c34a47e1a01e1f8404a47e58836431c294839501b23fbc80787e1803e3c023efc53d284d1dc60298fee8e171c2c3b882490a9a08d429585c8845f4894104822f0ee50bb6176826704021f44a3542eda09a0bb444747dd8c6a15ea3eac02d26791f4ea4e848311551f4631b93df00fa415a3e6cbd31f691f262ff823c8f87013c22d45bf89d618ec31a84b50b7e120237ec6410cf3005c7fb45a1802e13ac3df8bd3090112160ed942c890313ac3494407880e0c22176c54324c9060e11a8182857717dc8c442af89d6148a13cc1b503b9079e19c8454817708749bf40ad81ea04f2034d1250279019e185832e80cb085c8fb402599ea2f8c1158cf0804730cc7064017802e00940f380bb015a019c032806900460a740ee8bea839f4d2467f402380d2009405d8065039e008c61b41cf804a02ec0e78023a0f6008a034c025017602b40ee801703ce019c0328069053a3d4417640698046005c034806700ca07965f885b68047008c8768ec08047005c01280bb015a01a4032848503ca075413c82ed004636bc2db4279802e12140ea80bb004a02b40f2806700ca30445f58c25004608ac6ca41cf802e01a40e781511be608ac70741cf80d2019c69980bd845634e2035d1d10cf5008e14e81e6802f0abc1728279004a073c3ee81e7017a02b4035806900ce019400b802304e2083c1048e111be634cc6f68ddf0cf216a42328c130fa60b4431f8480855f09e401281cf0fba079c05e80ad00d2019c0328017004609c410782091c22377c6f486790b521f7c6099119055e1db437e4279804a1fa413c87ed0ed21ea43948303004a09e43e487ec84f3079c01282db05061fa403480670cca0b4417282790fa61924967427983ce009416d806900ce0a0c33282d105ca1fa461a87d110aa12148f691c92329073e0e78025090a132c3e141cf804a02f405681cf0fca09e415d87ed0b42009415d87ed03ce073c3f2806b0fd20b6c97f85cf0bae3ef43ef42bb804a079c15d90ef0fa2073c3f2806b00d2019c032933705b60a0c33282d105ca4d1426684010f9a0cfc1bf42bb804a079c0e780bd015a09e4034806700ca0aec3f693370fd20b6c148829d0cca384416885a305ca1f7c3e3d4c906050aee01281cf0fca02f40568279057616862d085af1fe61f7c3f087d2857700940f381cf0fca02f4056827900d201943f48645053a19cc708879f0b463b4c3ef87e10576495a3e0c5d10c291cd61ed83548b3712941d34577894a060217fc63f08b50bb6033806519962fbc0a58be085771f4c2699136854b16cc70841cf80d601942d6938282df191c05f402583ce0b4c01240bf8ba2384a012c1e7054a166c012820502de02fc325829d039e43bc035806910e615dc709886f0b9e168c2cb41cf815a02f4138806b00ca3e642d6818f109e3f9439a416fa37a009202dc2bb1ac10096012816f0b360a940f380bd015a01a4032805b0f8e0ec413c87d50f8221cc3fe82ff0b6e35dc3258e1303a2073c3d48fa507be1ca420283030ea60bb4a3d47d5804a1f523f8c32522251f1e012859b0faa1ff4268884e817f00942cd81e700ce01943e382fe804b05bc15281e7017e02f40128023039205a440a910110b2115c87783a70c761fc4408823d0b9a201c40684c5112d201e86482e7108a1c5c42047f1854a07243f881e7100e079c0b48815054a05bc87481e705b220a23f8c64b0fe120562cd82a503ce072418487250eae35dc17fc2d910ed05be2cd82a503ce20540b7887705fe07240b488250b5a169c40d42ff8ffa192c17f848503a21fc217fcdbb05fd05be40a82a500ce019408e88252202063c42c816f0b4e072440d88970986217240dc64b0ce643243d082e70eda210c9128840902316a48148cfc8b370a942cd864b103d1fc692483088b371fc415281e70b360b64408409f813e01ca408c0bb015a206c0e481e3102220a644580bd015a01ac034806704f2085c69c8e0b08ca383a40dc80d03ce02f4056806b00d2019c0328279042e366c69c8e0b183a07440e7816f028a0a747078ddf08ca44ec821481180d6019c23e84f109a62dac45e459b83ce166c403c2d91165166e2cd85a917e5166e0358065070a166c20a8f3f207d1fc603580650fe2205440d8807116621742d384170709201e40d82a5099e)) (q (ReplayFast.packedGroup 6 0x1126297914908921a8a82fd05f1461434659d84cf13c914fe29f9328a19b27a42628b9aa1972cbc26589b0a17f2cfc26789e8a17326442628aaaa157073474f49e1a9ae12fc26289e0961b269c2628b0ca14712fc26589ca944f289c26784c112d9289e51384c512d136e621a84eb1b72511a798c7a90e521e9c3548f310c290d2e1428d5d069621a2850c5290471410e17592388a37186428d830893ef2d3426789f69fef284c568939115ad2ba627591272859273e8218ff6933f2ba44e784c3133d2ba626284d115d1427e192833d1ee62bc4325914916574bcc5958af589a22bd2662c345066a35746625097a226214c84ac45508ba10dc6ae4f1d9e3a0df2848d36d26dd25064a084cb119d422e4c384cb15592bfe57f84d113d1421633a8b3ea10327a433ac5d30ce941f61eb9317263541e65a690a5152541de21b8832a0bf2d245a880ff151d2b7e5b484c915bd361e278903d1b0e39ea82bc4c514992f56273909317aa39ec1d45055827e511421c8456a09f444c88a84352522528419a83a8a09700bc1d45043899e25c44f189bd130e122464a503f92ee27cc852898c9ed33da47aec4d11eb93fee58484d113f53ee621d84e7255d248e4918b17092e24ca7a8c6610b4128a651484930932237a095cc9b025613442628ac89b0f10447fd903c965b2cb426384cf13b12cb659684cb135d2b3e25f8998933b3ee4567899c95a32b444d884cd133d2b4626784d115a104ae64d8d8702552b4e7a88ad2966340fc4d984cb166140fe26384cf13b940f683190bf1f693fee211836520c613c47da8ffb08f9402659d848916e1400e324864b1475243646784d112193fe64a982ef11cd2b4e56984d11365382e19e83d4991f0d1402a845c97b3115c5ec8114957f323c55f4acda5322b342618b1e9337266c7054ff79fee2a226cad2a11b293fde51590a516713dc63238f709453239424b8a289fd7213c87d4fd5a0964a6a7decb47092e256a705ce0b13593ee656789ae9f5b0f54a2992f89f572d1c2498bb29f3327c42678b46912b10ec44a84b5095e4a1423e4d53868a0cd4434487d8cce0d94219887d21d12a061738a808b2f165c9428d528387071c0e1847c9aa712d431b8d529ee73dcc26584d114312b5e56b89b7099a269256bc4cf09a22b5a7cac8df099e230278bcf171452132c4b4499b899e13344cd4f7392ce13244b74b2ba5e6276a509cb2b142613444b44b2b899e13344b343d78cce0f5a388d4db0e222caa74cc417067a3f9c88a8e989ca34864728478184fa1e027b8c6490c9628f27b7c4c309922e22575c4c5172d268657589a109862742575c4d1098a2baa6dac4eb1b6a1a5a50bc4d1098a285a7b4c9cb0986266a7aec4c515c93d4e17788709ea3133c26689a09e3f133c26389e09e2f133c95f4c95846e3252783c0f522553b8e751866518fa07ba76cd53f20d61a4a767c2f51ff13b1e78c8ec3914240ac760c5fd074d390e72191be9d7b03e40904ebb82020b2a75bcce909ea2f4a75ac3430ac53abe3328cef0d2a09b41684ea385e617d48d44d65a1264a146b24e9b800a228274ccf0b06f93a1e14e801684eb030405782749d0303141b34e698c6a18f431d83eb01ea04f406081c31cd139fe05880c5085139ee65985249ce713142688ae6842b45b410a4e6d9116156a734c53b04460112543ca83091a2a1a2f8c6690be2087c2ca4e67a4fa26aa71dc33f20a2105c442925d041a0f5404a8f571c75399681281cd03a2250a285d3130a15107e20f840f018d397e05980c303c5397678d80f898fb199417a8c7c9c4f4ac471390209ca345cc84d83869c8f391c5898491123d391e24b8489125d2676266899c9c8700341c14e278b9e4642709c031003e083a705c4d1159937be90183f71bd310d4a4f4de3815e4ce26efc2f505e6365a6eec29b0599374e22986409b9717943114daf886a19026cdcd5d08b5365e2098425018d36569b58b2a9b2316642224d8f9ffe0e026c6c44108860ea484684b8908b007c4224d5d823e35726c3c4c31351220e44184890922249a6bbcfdd1a4d35c63838c4519d135ae07b818c88d70d44091846a9ad304e41184d6789e22f4a6b2c4e72569357e19983cc9abb045c0194ce999fe20bc67444ed8a52148c276882e9aa718ec2ca4d4f899e13044e54d4d8516506a6a5c21d2811180630080c69a830bac7a64d398b8618ba697c0f50599349e63d93dc9a4b0d94a464d1b99e6346676f949a8e23536c26789d68caf051c7ae426b89ce09aa178c3a50b8d0b86092827d05e2195c3888f1f0e32134c17081792405345e6af8c4f029a3712686c1ff04851e0611b878099ff13dca8542ed8af60bb43494cfd8a5608d40544cf58e0605445ed4cefa8f21a52674d4ad018d3316416845697a72f4c3494cbb8cc22eec3204cb9823a21b265bc1b7028132ce05980c303b9324e6498cb3076a0ecc65b4cb39cfe0efc65c4c9399763a1c1dc8e8098fb13dc34b4c4585e645025fdc2e703aa46dc5fd4c399dc23d6434d4c3580d20b42619c0c30c1130a606d8098984b14b4609c08f0b213046104935124492ff60e68c26802f005c8d74bf3802e37ba37dc0170df508c600b82308bdf005c2f745c3802e170a5e9c01717a50af600b82bc97e3005c7d54115802e04525f1c017200521fe00b887e8e7f) (q (ReplayFast.packedGroup 6 0x19cc3d487290f4e1aa48688d4f104a257a3e0c2ab040e1c5c32586730f4e1aa486888eb0f822cdc3308f30840f19d4155864b0ce61e843bf871912ca273c29792e11c4e0c9410349658556192c899899a92bf420486848eba10a434233ac2ab192a5382215c27b0d310aae32581cb023a10ac641845d064a452415583490fca19d2155c11d08ba320c475864b0ce61e7c387827d05ce48d415581c902462a92475c8eb09a2131453c48eb91d6255626189829263320c7b449218416083400b48eb992a25f2215c1cb29fe10aa429c4bd10a510ae0e5811d08563254845442b8c9619cc3d0852f08564b8237ccb87098a275a215c32521fa116ca6c842b0df1232632586730f4e1aa4569812b11923fda471d25d067e319c20a82b328a623867c7837e919313ac7a88521195e2672460c3750a4121f62668b0890432084876481d89d62c7a400c8591ed119d632586732202115c40086370cea3cc4866480195d627921ddc3bb06f211722eec4210b5a3f947d48f6127ee4f9ca9782711e46310c21384ed1ae64dca253ce27040f51fc21082b31f1e081a24bd45306fd0eee22b817702e610e40ec814285d353fc0e5420786fe169ca2941cb83960ba410388eb0922125c51f8a2f20e221f442b832514c6463452d420785d2072c32582070ce61ea439483bb094e248424989450bba4df44af45dd8fc6359a253c3bb05d2081c81c891087770ba410381cb1262429c24689450d8a2442103c2e90396125c24c8207077626c459781cd21920b94177906316990eee10381cb09320ba41dd9071064a2a7c32586730f521ca443e885712aa46344f190f717850eee4ed903915e9081e0e5849105d2081c54e42e985d20eec7ca84a705d20eec1a1911311c6131446044a785d20eec47385dd1182129c32288f1153e132c47245dd85d20eec47388e10c922304253d149064a131489243bb85d2072c337849707762904514881d144e359c273843b146a4abc2538a2c8777072c17483bb10ae12444b583432226131451b43bb8396126424882e90bba0eec8388325153e40e443e930f22921fbe4b884d114351776248896b09a2131450a9115146d129e3b4879f1da61e843bf85db253e1a2417d8389094e424c93f43bb94a228e443e907126f2294a174c64b05d20eec33987a10e3242942ee84cf1185177638c90a511e90eee17481cb092e17743f7864b0ce61ea4394879f1da61e8441f83bb0fe60bbc918917510e2134c0e690c713651fce38c90788777192c33987a90e522b5c7fb83bb22e91fbe32586730f521ca424b8499255626aa2eec20715050eee0e490ec85d30eec17483432226115487780fb086e1774a81867190663f32174c3bb0c9619cc3d0876d0e320ba42198455064a460488d42e983960eec32582e90ce21b1619e911e8ce324348a48325222617762ee84d1098a24222eec8cb098623121ddc3bb10ae072c24883bb0c9619cc3d4872921de0d0c22a911301f610dc9558801137220cc2618fcd132916f64dd84c516a90eee32586730f421db41dd85bd20e20c948c0907120720cd45ea8f688b7b072c32586730f4212442de87190bb916f60e583bb0c96081c2489149064a447c2978981182629da1ddc1cb093212441dd903915e2192ca7e9148877726ec262909f22262d521a9c5ad11090ba68489149064a444c12584cb098a24e2125c8cd091a2322103c64b0ce61e7c387827d05ce0aac0a790c88397072c10388eb0cee1ea439492ab12e9081e0e5864b0ce21ea4394820706060b9c48042078c9619c43d4872903960c0c17392ab1315074e18182e71519072e89b81cb0cee1e843d487090e520c249ab88e711823e54268819b11ba09341028fcc839744dc33b87a90e52072c9559144839719dc3d487290f4e1dec3d0877f0e1244dc8a7830906064aac73381d303960b943f787f50fe6259474f823727fe0ba443d90630496081c4b9896b1ee214cc1a985bd0d8a0eeca62514f8cee1ea43949357255625c28a2c6770f521ca43d386a912ee05bc9bd8615060625cc8a2897aa26f44dc33782db228f09cc725510f839a443a487c9430806243a8a2c2e50b9e4cb289bc66f05b644dc2d68e8e90d30cec43451378c9644dc33887a10f521c64394911b255632544c351418c6e1a5a89ed109061144de32591338ce21e843b694a297970bac941495593d6255487b8bca9cbb39740905131898a130c4d2512784fa11226c3d1271b0d44be6b39127817240f2892d11311c5447e20a8455079a40542904acf942e259c261896c8bbb429454c43538a6617741a9856c932f2b3c4cb511ba14a23f2887c1d513b9322e0658c8a869718fc1a54d678cc6359a355c6470d550c861fb8320a06f035481b4db58c7236d2886c5a326353ad62d68eb487af168c1eb40bb8a8202ea885c41b07a94196279950c862f0c5c8324fc784c23ba2645c0411915391e01c8fc68d4b055c35249599c8e256281bc3db206d4076141901ca21349cc46781d513ad399e4b781d51181269e7338493091a269a541ca830912125c47b4a8391ea124454150f7839a45d2488c91109a2234a6f7cde90752030c8708dee9b6b18fc6da9446a1eb0c64879c057069d3fde7fb8ad2a1c7331422a50dd944613444bd46a386121a8c18150ab884243b4827852119663fb2351d0ab0015) (ReplayFast.packedGroup 6 0x235a2b3c9990ace2fb2573c1531a112b8e45982a0956f179464493ef0c492a8e0db8be4953b108c2944a9386ea14a2546d06703ba14a2434c11f14b511e62608478869b0d3443449ff85de0bac4ff4a7d9d3e4b5c265950893b30c74781933a8f0f1e1c92992548b8b150c2e289d894072ad41738a568c1b02c4059860c8d17280c55142a98ca21a2c15487b68f0f2d443c38b4c94f3076c0ba49b59d3e133c500481990322c9c26289b49403541417582ef140129de31a8a2884d3173413485c694db00844378a4294c7131c4634a5b905a438a528c0b10129292e0e8894894830bbc5094a3f9456268a50dc015143528de2658ae2945713145764a29a77e171a50dc93d0986244a50ac5fd0d310e961d28de8941b4cec1bf48a989262cfa432c86510f222a4243888c93b708f400249199232133c26088ca93b30e742e649d7988e37040a68d5a8bb32d7c2ec8da709aa2e124e7c49109322b6a4e4d30f0ce5043e077810e935b2fcc86d49ab811e09324ccce5302a6053466a4995a35622024c1c5351cd1041e40681068acf159c60049818bca1f7a4bac53b0ac11c6ea2c871b114125c649a893d09b6258a4b5c0b722d12596010886f2055257e9028954800b00142e4426984d208f24aac5c90b96022c33c49319bb2316c0a68d6e91d7383c5ff8df29193015c75e4247919208ac5ee8247185523266f28ca5048e381244ac66d16d521d66f08ca1048e380a438c02f003e0482412c0c503d91e6e3cd87f8800300e401b800090430fc4291426f84160834743426584de099240ed44128be1a5a40cc4cf0982274a132cb691772136c132426f96ba09bc132480b84c61822135c66b026e09aa400c42121da419c83d47f795b213144ca40dd81ba473a3f9cf6f15ce12fc57947e18992130c26889c881bb0d249fd926f00a2025405980dd075e3c523e0c9b7098a2ca23d6d0c7083651fc8338f768e2f105486390df0b4e21fa17fd0df08360bfc344d0670f5915b629985db0d1211842b6467588ba115421090c520ba419c76b45dd8bba13444aa45dd94f213144be44a794fa13444c3448198fa19942758481122e0fe41d4881f005e061a242c6650901109e3b6877f230242f49c2441d9a9e2c7c26289ac872b19d4588432b98fa1c1c6228863090a031a17fc41b072a431a174c4c509862662155c9d9098a2e220f4c6650d2d072ea65894a802b072c00a81e9149629b43b487a90e523e7c50641cb85560cac00a81e903960bfc174833f082a0acc8328a2709ce4ff421380950036061a195c01505d2284a17fc2ab03d20ba400a88e314250ba617482ab802a072c155832b039600540f482ab05fe20fc20e864526cd107651a84cf12f50bfe0e5801505560bfc195ca2b099e25c217fc1cb002a07a415582ff0f2a4d9a17fca27142613ac91f42ab9906047442c8ace85033e5c04a841d0a5109fe4b784c5148907a600a81cb03d2112478b41e9802a3dca0e9c2ff054100560e5801503d209fc32586730f521ca42ea81d284ff00540e58ad11906267a103d0cb098e133c4ed41e9802a192c33987a90e5207a4a0c8ab683d3005432586730f521ca43d0876d039607a40e9c1d3099e50644c541e9823a206422e41d38c9619cc3d4872903a506561a18d48802b192c00a82ab0ce61e9c3cf87a90d523b4c394832b032a07a4253820704fe4c8426786190612130420081c920e6149c27389d484ff00541958195055607a425382070c9619cc3d48729099e202c6b38280840f192c33987a90e521e7c76987a10e3209fc990820720f109fe43a8d6704fd129e00a82ab032a07a425341958656192c339879f1da600542ee8195099e1c5c990883f0f82449c4c847178c9619cc3d0832b032a133c38c903e832b00540e5832b29f6192c3398717040e065238bc71721a117760e5801529f61c5c38842078cc63cc20cac64b0ce61ea4394879f1da61e8438c82070fee3ab40ca85dc8f83111c26790d1264227a22eec30522ea5412195c2ab002a072c19594fb094f192c33987a10e321772195d0df083637d486381db0fc20e52193c5a320f90aae00a832b064e0cac00a81cb29f6192c15584a70ce61ea4394937d2591129e2738894864f072ca7d883f1fed0aae27882ab08425432155c66309e21b2a00ac1cb002a0c9c15588e3002a192c2538489272a19d626789bc894f00540e58327055619d432586730f521ca43cf8ed3094e1f044d68415098a207429044a7802a072c19382ab0cea20040e5864b0ce61e843bf8015064e0aac33a852f22920c94253879f1da61c643f98f5320bd200620a8dbb0a42072427590c905ce2a123f9c64b0ce61fcc3d047f793664c844db47c18c962cfc41082ef10e2402233ac64b023a1174192914922022002155c64b0ce61e8438c82ab0baa177685294e08bab047487342ab8556112608e8858864f072c195832729fe1774464432ba52a0ba4193c64b03960c9c38b899a864f0474971893085571c5c6ca4207951e4c8454940158cea0054471820685034df44fd427fa6fa2d42103c2070cea0aac4644207802a19d42ee81ca802b19d428782ab0c9619cc3d487290f4e1aa43d0877f0e321e7c103896507621f04267882525c242d42248327065609f4140827f207e1fdc00a83090c2a18643a985d501aa1012412c4cf0c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c2488a970e3a2d524a2cb67092225123fecb8f09862be237cd0a30df11a3ea20945f18650ebe96c8b8515e10e8616d82a10d1e07841d78a1b0742103e00a8a328743179c1d085991c261ff420b86291eae45441ea805912a90e862f3820b0a6e228420783a11505286e139823905b6392a2f9cec324ca48bc92f8698875f0b6c763851b1f1a3e542cc818d14363f9c7c185f3075d286e00a81e12546286c5bd8ecc9f2b082c1068343002d3e3676385e70ffa3e0e5f684171eae18a23fec2ed12b218d43fe4f77802a4b9a763d3fb1c25146e28d92e697bb16cca4c468f85b60a843478e1327f6363c34782db0542384c9fd802f027e14e42e283a1222246aca29905117ba0dec7674bdd85b6095448c468f8d1e2f746c7c01510312f76347801515c71b145ee468f85b60a8434785370a8a083c025805900a21eec88589588f7716cc802468f95c60b6c150868f1b1e083c2cc805900a2111432082b30f75363e16d82a115c61a3c6c7440f92b2103c44794011e21363e88894531b1e3b1c767c37f1a7b34f45464ec7882a1b0a6c7c33f1d8e2852347c01d005a07cc10584451632223c2e685c90c8216cca29868f1d9e0acc20a8d8e9d9f141c2904ae385b60a84767863b0c6a14dc2a2845b0b322b8a767c2db05423b3c877820f1edf016422e4ecf85b60a8400e802d03e6317c58c432b8f7e121419585f709013b064fa84c51749378621a8c71097a4bac6ae4bdd959e17746718bdc9783218c1e84b4b9696133c4fa4a5f8cca3b3a319c8710dea378213ecab9177a2cf452f8ec117824b3432a827d0c653d4e702856097432e847a9911913cd3d4e5d091191572297c7e18b989cf70ebc7808e7a98bf216419e82810565206e5c0881b1ca528ce11c89491466329462f8ecc8ba3205c2a287c8880f23bc6528ecd080e132c5da85d117613d462d084eb055e18dc71681b5096d3d1e9c78c429e6327bc2688b0089db52bc2764f15a93e0ea498f80c321c212da729c5e71ca615ea5d0cabd13de2e847e18a669d83297c5e090a5157137a62e685c70bfe3c426c6cdef234237a234bc665059644ac34b4b339172203c425885f190a226258cc9551d82173213bc45d06ea296c0558a8c814f02ac05b8277014d28ce5198b1915222fec599481f8b7e0abc2758cb31b1a207c25a8ed7a0964232766c979138a263c5fd89de9867050434c80c118652ede31b944697033b847ac869491df24144778ce312b9029e05b80b9101e1fac45c8609014d2b0e81e906309e2030c8054a6f958625845378b8117f62eda75ec23d1e32030406285ff03da1a6a3ddc01f0c6a37d475687bb0b9239a434c4ead803e00742ff85fd047a0e9c2e64e87887e11bc7c68696837f062c0df81c10d2d10ae21584b69cd33c6413382f7006241621d0c3a10bfa171a729d0410d25389e31d94231115383e1a693089c0b0c648f44a438c7e18e452183151b6a0e9ca3780c30d9537d634792650b8d28561d3946f142937ce40a87e4966b3da45958b350fe5379621090729bc3151c9284dd9a9ca01125ffc5690b910bc64aa80890cf20bc401949598bce256417686290c6a4fbc447440f8bce106c2078a83111e18d42bd87db0d252a0e7888f19018229de2828fe892b30bb43618a768d031dac3be94d90fe64bbc34089a0911340e442947e7911212443f343a5874a3572491c5290a420dfc1fd8fec89db031c0ec84ec91070a0c0898bff05411e4633788831506248c4ac939f0bae1e42426c6650b4208e427c843b109a1c126d3cc7d09e238b264bc6650b42161411c4bff8262353400681728f9319e401991a10b8e1f242e643398672468403749eb93423cc433b498d897a2ffa4c4c79f1da626343cf8ed30f4e1aa46ec84cf13d626224fbc98d0f3e3b4c3d386a9192e37644fb84cf273e2622134c52b04d135066d38676992f325c7a390b28adf14b42b74bcb87fe220259ac64726a927ae821939f05d634844ce89eb17123d324c4c991223a2622584cb31165a53849cf8a8f9e3e2cd24fdca850f831f044f6c4cf1611263654784cf13f627cc4c68bcb13d92a3e5a887871a822a3a6ecc7870c2937063098401084d369e79889c29ae73f8463e84eb090a0bcc8578916892f125c1e64d6f9b6a0abc2d082a11a9f18dc84794469a53415c4bb478b9d5a1e2c7664a87a9c2353c78b4a45950e12242498a9692df132c4c348cd8bba34a4567451b9ee219cc3d487290f3e1c3c3d386a929b2146c26584c50b7a24e46308a448a37233425f851b13a123362de896f18c22332176c5e705d9353e3258d2985ce4b3a684c3250e3d335617089c4995f1ca47c14a03aa12280a58ec5e50a7a2c723c5c23502f21e2a652c1cd03aa277a64acafd09a2279a615c42115192ffe33c8dae97db105c7054bdd93ea1344582494991ae132c4a449658a6e080c4b24a0b8c2a3e7c9be85d714152a167cf8a8497ab0bac1778a0e97871ec417d84d30b9e32445dcc99d0bae2b4a5c4c4d3170f173c6484b85a5761fca5afc057009e0aca5aec05707012c9e5938159029e2fe2593cc0b02a234a258fc53d0b923b7c2ca4b098982275257ac3351ab929065208ad695e714f476f8f7d0b91281674f84c5140a42e41738a4e940b0bbc5024aeb973213144f34a7389a227fa525cb8512c6049453949999496) (ReplayFast.packedGroup 6 0xbfe149806d0fda16cc6da829113e60b6a149c06d05fe0a4c21540dda1f20372215c63d24750bfe036829305fe01b428d842b002a18f42b0834d097a2cca28dc287050a18f431c863f00420d1c53642ff85fe0a4c03642ff80da146c6da82ff080d146e31e8a4300410bfe142863f05fe005459990e285ff534c1a6802085e349ec597406d85e20bfc036851b013a00542dd92948a37285403682ff05e20e321d2c20b14ed0e361c6809c8743089438d883c871b0054519929480db0bfc17889cf00da0e341d083a525b216ec3c043a580da273c17882ff071a0e8408e8f710ce61e843d4876d0e520c2488492251cc90e8625e811f022e222c2dc438d84e623ec25e8117071a005496c839b0ce10e3625e83a504160d0c01042ff85e20bfc1c687dd07410eae00a8a6b0ca627d21c6c2ff05e2273c036811d07420a7c20b8bed1ffe41a4314944318590bfe17f82f125950bfe178806d023a146a178c06d05e20abc6a785a085e301b417f8113023a04641d58a87084243b42908f8b09ea0bc441887e519d219e4a0042f185e209f600a827c85ff0eac4e78bdd071a0bfc21085e7100218a21c6c9cf075621a403686f517ba21c4a1b8959071923ee2d98e4c90d301b408f8c5f139e01b4a1b8a87071a0bb440b85e7150618dc31a88690b92115401888fa950f0eac50ac5b3139e52621d5c8e300da0eac08e8a15080d28fe3df82af1ade423c2f19446942b273c0368a87053e35ba1d5c06d07560a7c7e683bb1b1e13aca408121082a0cfc40fc04f07a90eee19f80208757273c0369437153a2b0440f838d802a28fc1d58ec10776488c9fa838d046e28544c7438d994e0e3471f43bb9c9232ac1c6c38d07752b06a1b8f51155309cc00a8a3f1956130c1dd4a9d9ea22a1e036829f0a6e008485b83170c820cdc1ba8df50a41273e14d806c92ab082484849399b3234dc0a68c1a8fbb1bac21545f3957a263c6128a7e8bab2eb40e889e68777274c0478aec86033e2c54e8f6485e3205c2f38a830cf21724a298e691fd21084a37837e80db0bc4180806d077617542f94781802a1e022f9ca87013917565ee885919060e822dfcf71119910ae00a809c877701b418082a105e20eec2ea809d002a273c96543bb80da0bc44aa806d21de4b2a036c30105420bc4036859917ba0eec20d842b15d224e4a16442b8fba1f921ddc301054201b45ee8e130b320eec27585bf254a42eca3043bb85e20c040368bdd0fba00545998be3077609f2036c30105420bc4471806d21de101e00a8ad480db534c888842b080e238c7b89111040a17cc0178cff028605cc03686730f4e1bfc119442b89d6178c1d1842b0bfe13b23c0ca1b09962acc3c08bb4952f30a490c86289507179c82685c70c6a206a53bc88b1fd5227e2f385371142227c2d694f6913f3c44992823c86030bc4180889f14df29bc880809c94df44045434a55802a4b62519c33f014925566419294922f00841bc88ea913f227c21084eb0a41227e275889f247e16cc88084eb0b420abc67f863702da245ca239453211a3f8c1c1489f89d6227c47184eb0b420abc67f85210c6e245c2088ed7288d227e14c90b711820082180c95506020e843758f768f032ec41178bac8dd7179c20b862927ce3d842828fe904c241d22fac5e7113e188c9f38f6101d240c453b43a187423dda217c72910550e862f382ed0c6a223c2e38e691fd20fdc93285050062030411e430192aa0bc43ee87e505e225541d087dd002a0c0413ec27d085e1e042978209180a304c53f430185e225541d087dd002a2ccc22b86370c76117440d8bd31d6e43b466285f503921a5417286eb0406081418087230eda1c645d047dd902e179c519841b0c524f9c6dd8ce9208e1f749f94a338bce0bb431a8421280218a4a5782709437263c4bc8ce313e905f652a817d17611e065608a1b14d5194e50d8ac0885f274c4d189c5131e27bc4bc89f5085e0e34329878094372e940be8bc8942b2af45088aa914fe2b0410b838d011e38346148ca292ab25549738955074216cc17889e5103127ce09589e588ae18dc22e8cff0d962f9427a8aa502da401c62149559ee2255446689ad90b24b2a4aacf7112aa21644e186730f521ca43d386a912bf0c249c9861892ab0bc400a812b08ae18ec3e885cd0b8e02242ff85fd19d125161a1933287430a6417883a11eee0084877833f252923ee7348a148d1f09cc47543a187420054203d0ef10310e8601090b706ea52bc47183370a42419c761926513590bc647d83a105b60a84203868f03c20bc44a2801512aa31c45194955802a440456a4945a43a179c2dd92a3081e4b5411c8944881f16644af42f185421a3c0f0820b041a3e5420793d30bce2044178945f04b23e1a347c4eb0d1e166440f841b25662ba449cd08d176d1a3ea71881e880f0b6c15088fb07421a3c7a88939002a101c53749398b3224e41cf94610c7637a249cd10112a91a3e16d82a111f60e8449c81e11f2a08e44aa89cf002a1a3c6ab88ef1a0a051c6de49cf873e44424aac239243a4a8c4a2c1e1197a387c6828dbd0332399c10b9024927323ec7a883a0885710ac450490b884a0df247dc0870032021405580b502f607747b282db19ca2dec3e247818a661e023bec9f31db6279238ec9450ff21dac3be895511f6242c38e893892ab)) (q (ReplayFast.packedGroup 6 0x199432087bb0a7a0c743838c4518fa43948918575020e10543f68a8d068202ac42a47bb863a160403682830cca190448581f51c26083c2a3804b00a2016415988ef0f75242e18e858100da115c4568239107a3a8c485891720da3f5c41e49179ffe0de47e5490b80da0a0c33286410b020c7422b8869115a08e441e88ef1e363a8c0f088fb1ec209c471e813d01b62fac40188cf91a6233c468822f118523ee11c88ea91df16ec37548ad80da17d440a8c7d1c5a13d44568ea30fca20c435c859c915b16cc139841500123e3c621486980da19940fd93b70fb90c762c0806d05061994320831d0a7a21a422b91230b3204ac9459461030e030c1d4487785064bac107804b0b320edc43b86c70d2d21de14186650c820a641668dcd0af20e0a434c06d05060c7433286410bea115c43488771d46462c7a182f51146508c7d948a38fd2141413880b9115921de11c853d04e604ac9458cb10136026400d90d690d301b422b881b902a04aa18ec58100da199418e81f508ae01b433282831c261664107951900961eec7519169101b0a649ee431d80da0a0c33286410b02115c40688771036151c00f831d11463c741c1481b901a01b433282830c82160422b8877103621a400e803111464c64802933b12163d92451c581103601b422b82830cca19044068877013643944348ea328ee08e42fa88a31eca038465848a380da199414188eb1f624f9c506487786320d3c00e8546901b01b42c0881b21ca115c4348ea30472078433285f50256508c2bd85e7209a317440882e505ea203454b84b10b3a200ca978beb23d6235a434c239107b16cc1398e709037160403682830cca190440a8457103607d441ace13041e54642a3804b12b21eea40dc06d18fa20542c082830cca19042fa90e51c5a1aac4008ea305da1ae478d813d19c251dc60748018b6609cc00447ed882a0f341598e7b107250b23f4c0af1d411f7603690e5056a46a23edce7f210d194e7be93b68b0301b414186650c82448429d858d00da0a0c33286410a7244842c085550aae08341bed0051eca02cc071837c8b03194c22b85f50b02158c2d687aa8b03115c32985f50f56160402683771eca03845c5458180da17d414191210cca190432984570aa61eac0368ea31c223d849fb93e70b011eae11c827311d61e067ff8cb08ca701b414186650c82115c329471ba76e1b7e9eb869486fb4cec1be46b9a7ee41ec41a85288d571b7c90c85288ca7194c0364661809a3bb473c46538a72205429b8c7d1c5a3c04633812a820f1a540df81068beb17d40368665170117d676f806d0cca0a0c2ff863b0bea07cc7888f19018230d22fac06d0bfe19842fa8435192e194c13982bb0ce316cc73842bb857612b445546539d4616ec40885e700fa08022fac06d0bfe199475e802d0062111422e86710ca617d42f392b105d9194e76f806d050617fc31d86651d7a00c4016844508ba19c4679823b003a022415188591ca21f4410086ab03c2194c1528f6501c602bc03486b912aa4b9a355c66518fa2f4c0348c0e8ce301b433286710bee0dac3ef467180da19942d9885905d9198603685ff0c763b7c2ae8661086a227c64b8273122d198631d806d0cca0a0c75e802d21de3d4a329d2e70cee1e843f98e611ed117fe332946b28e617fc8d4446d88da0dfa2fec20913cd17ce8f08c30854b09cc15245d58baa228c5b945e18c3603ac43b459d8bce365c31445818b5a365c621451b8a7a17dc679858124c51406124935d06050d2e089811900650bde0fa907e84cf17fc2fe80c682fb19842fb82bb0d2a0d2c3ed406d80da373c0be8d8f0a3601b43318e530bc2179c2ce8261082e18a20bec06d1b9e146c0368a9f02fa462c7a1850105ee099c6448f7682fb01b481c806d153e146c2ce817c83ff07fc3f4417d802a05f42658a1a8b3b198c176451b8be61674036851b207202722f9c59d00da4b6454f8ad48b3b167403680150a7a17dc68c94aa8b3b01b42ce8ac3002a373c973459d8a36167403685f30f564b9a2f9c51b25b216760368dcf0a3601b42ce90392595167628d87f3159e1aaca6c4297886614dca698e0f24ee008414b90e88a3720fc03644f789ee274c26189a289ef134451542ff897a444c57a9100851b169c961406d851a0bfc036809d002a14f42fb92cb1ab24a52146c2ff00da19842d0828c875718ec2f18560851b0a346c742ff85fe01b47a1918b038e0bdc062826109ee141464182db0b4e393217fc4f705fe0eac28d8c830b3916fe25e8535069a36ba2cec27305b607844778ca51b51146e27b83ab25cd13de036866105fe0eac6dc8ae287570bfc00a434b87ee22aa17fc06d0cc20bfc40d8c8885ff01b42fb86610a7a34642ce8d1b04e60dac1b99113268e3af40f9845d023a0b6c616428d857613dc2fb932d05ee099ca54424b849612641464293905e14a20bec17d15650a466a9933282fb2e3c0be89de851b12444dd406d80da0bfc1468291002a18fc7bb839b28460d2c04e4291851a0bfc0368db50fca01b46da828d002a206414985b304e63934036829113ca0b6a146c06d05261fb41468bdc85ff0bfc52a82ff052601b43f682730b660eac726829114dd0eae17f85bf25b10bfe149806d1b6a0bfc00a8f690756082460285f2885750dc00442ff85fe0a4c03687ed17b9) (ReplayFast.packedGroup 6 0x2ac7b2842906860dfa034c051023e317c036805100d220541398665286e026c3e98b81053e002204dc06d102a0144141866518fa045c09e8069188a211404d80a7062e18ec08f83011c5a09cc0878b8105360a7c6938c190b063574767851f03d61f3c3e287d70f061f2a087c06d102a0a0c028884518fa38b427a83a71155029ea1b811f04e6045c22a901f10aa51cc0558a8d06ea002204dc06d050601440348845102a047c08b9121062e041c04d828124dd026e028811700da0a0c0348845102a448418b811f060231f409e809b250e0a7441980ab03ba275c3e784c30fad026e2d1806980a2047c180806d18fa38b427a8117027a205433282832676026c2d98069062e0e0a034c06900d9026e04d810f292d026e036866518fa38b427a82832676014408b813d102a026c7a48317086e01f40838b811d5e0b941798e2d1d9e100428f882f014e4d143f3409b80a250dc036866518fa0a0c08b813d102a047c04d863b062e10dc0838b811d5e09dc14e8f4f1a4d041ea6988330041026e03686650506190429b8959111500ae014802b0a8d01c6686800880d31994141829b07d5014603880510fda01c4028806d1d46041c04d806903124c647eb8f6127ee54ba0c4c06d020e0144038809b00d219941419319082e4cec1c2409b9d4618ec3328283101901a60388051051a041c31d85f5111e01b46f9809b047207848728069122e2fac0c488ce80d3199403481c5056e07a2146c05129c601c20c4c4cf0996246a028c07104e60a3442c8051047239c2028c1070b16110c146806d0cca01c41a288590472078414183cf00a2200c2578189030e0bd434d857f05a101462cf828d00da19940838071068a18ec42c823903c23e3c0288095015e01a45f584cb05c50f3e2cf828d00e20d141e78859013a01b411c82050bfa17d4083863b268e078433286ab17d601a40e282f50ce21a6a355c20506e6003493186718b9e1df4103934d0e2117f653182e28b3f0a342fa8071068a216411c82730f561f742bf8e708b170a344d68070879f0d1492e8070868b0a34139809b047219c403881070c7648ec1a294f10bc50d16083863b00e248ec106828d013601b43328345079e00bc2c58095016202cc3f494f88b170cfc93743cf89c618ec91d820d041601b43328283088a38144ec91a10b1601a475782f3083223841e7458b8cca030417a8cee868b041c31d80712476082c036866505060854400428d80e2041c31d85f500da205463e8e2d09ea0a349a38c45202a026c1a284e3804e00ac222434590c62f0441c8528851b01b440a8071020e026c08789cf115a01c2087c06d0cca18ec63e8069121648ea04dc85900e3043c038828d01364a52146c06d021e01c47a182f523163a8c0838665086a228c0878071013701b47a182f50bda462c75186b9051901c6038809b252909de1398cb0813701b440d807180da17d4083810f293601c431d8437086a10e404d8277040a1eec96c824ba122092c265871c84ef07840c6828308ba30648b987bb068a17f459980328137041c038863b00da1994141845d01360a6402c8d7681371174355806d020e18ec13985f5021e0a0c60c834504ee0022038c10f0b3e043c4d1807104e608e42d18e7080e3268c087810700da199421a80711d46462c2c588a280e3041c271809b086a10e40c6843700da268c0f085f5021e526c31d866504e6065441980ab016a2ccc7b280690dba092c2d180708dbb200c5f587c48aeb235c2688912821f043c94a806d020e18ec332828310ee3a8c4068107086a10e40c68703021e078422e91730aea4b642fec9550dba092a2bac45d22e61c0c083863b0bea21dc44784350872063408781e1100615d470085810bf915d6036828308ba45cc31d85750ff60d14101882c90ef041c21a8703021e21dc10283ae90ef1c0c2d982730bea11748b980088e07043c03681070c76199414187031b5e4a52406d16910030a646934703a1de043c56545758fba1874658410f820e18ec036866505062054400951b2676043c381857508423b3a381c80100da1994083863b18fa01a494b820b10ee2004083863b05324a5a330c5ad1fc9043e0368815020e199440082831d4618ec63e806908ba0c94406810f040a45a416890ed05ca07247b485511f7e1dca087c45d00da31f471686ab088e199414188012a364cec75185f5020e18ec0348815037e143c15190e50d721984670869105a2463c0648cb10e062f6c67a800100e61abc35886b50db23d6c3ae8f6728d2043c66e480d820e18ec2dc880180da205408389a3101a20044e7ce131b2120064d185f50d562002406c06d0cca041c31d8c7d00d217d414184391c5a01f42e68eaf101a01b463e8e2d0cca041c31d8069050617d403e85cd1d5e1a4422e89a321ca1f744ddc6610549268e036881521de04aa3e8c7d1205520367a7880c92b327ac599490b84160a6443bc63b0506349c77e82228f774b64595935715e1160659a820915e115d67f18e04863b17247568b18820f01b42c087bb05064bac083820f00b20a6443b410780da0a0c3dd92eb063a115c2fa8575020e1eac3f6c5ed25591e063c088fa820f01b414187bb25d615d487291230cca190429e831d102a1f9413981071c223ffc330926e8aeb01b414186530fb9041e03688150506))) (q (q (ReplayFast.packedGroup 6 0x29e7c78e1080d301b40288a9f014e0a0c8c285410a7e01a44448d5c814f014405381e903fe07c47a793b720c642b427c92ca83ff01b40f480a700a20a0c0ff8ea3044607f437a918304da43920ffc1ff03d2029c8b682730b6609dc37a822301623db4004427780da07a4053805110d2439421d826d856a418c96541ff80da029c0ff8ea304974c9411141ff80da07a405380510cca07fc37a871a83ff45b4036866510d21f74872863b087610f421f826d056a48ec18e8cee83d3029c028806d0cca0a0c8c2843303fa194c36f40a7814e0a7c053824b0dea21c413b806d03fe01443328283054a39742a380190092015c02793d103d20adc0f082811bbe0e1a140c7d90cca0a046ef846d0d250ade0288de503fd0a9612580a703fe01b4028866505060a6c16681390242015c14bc5ad0ac50a365788209075d092e146806d04ee07fc02884331b9e13fc141918524ce2a7c75180a7052e09c47c2931108aa0c9412592d8852f014481c806d0cca0a0c14d82c900a22a7c0f08433230a13fc3ec943708aa0a5c18c80290a8d0a5e75180c71bbe18ac1bc80ea851b3ad40ff427780da01440ff80a7050620a440b85e71b623ed49658283230a15146ae424b8fe6463457841ff814e0a7c0368273014e0144332824b1b9e09dc2d981ff0dea3974121804f001107fe0289039014e01b412580511b9e09dc332843303fe16cc139842a84ef092c0288d872596215c028424b80da014405382831052092c13b86f50b6609cc33282a51ffe48240048f1905a109de08b811f17e202ac7b282a4849701440368665052e041a0c4c189259507a633293b11d0e0b420c4c06d1b4e01420bec7ff098e2012053c06d00d201446e78da7259501c63bb862480d343a4028c051053e01b40348ea300a2029c37a80710446043e2d385ed100e31e2038c05100da01a4332828300e23d0c17a817c80e3062402880a700da01a43328071082e0d4c4778e5d00ae207a038c06d0506199402880a70dea01c40c48069021e07a42bd888f05ea18ec14d80ad07d507a6028887121e601b4751866505063974319804918ba23ec99d827101d20dfa087c05100da1994141810f1306349a087c29b00a1029e03680691d4601443328283022e047c053829b06720edc34b8edf05ea1b1c08781e92316378445141e980da0a0c332811f06720a6c75183eb044623bc21a8453005249bc20f81dd9f1e125a087c06d0506199419c8831006607f46d7888f0fc9029e028811f022e01b403486650506029c6c6810f23163d0c42282f503d208746ae8f03015630ac282410f80a201b4141866500d2029c6c681171d4607a4111802903f6114c4ba94370496078413b82f50d8e228c83786932676463c146952f01c6043c0ee85d50ffa082466c8df0851b0e0c140c61d0bc109de141829b0d2d092e33282832a364cec82e41e980da0a0c3328051022e0a6c9ee41dd92aa092a087c58125b1029e08f8117131a0bb2034c051053e01a204dc419070901a6036866500a201a4053809b03d20a0c0ee810f0472027410393570e21043e087809b014e0144034887100da19941418c7d21c20a0477d82770c8216242bc841521423e2c1c2428198fa087c37a88710cca12143df94472076161c2bf858f1ec6218c5ae427780da1994034827683bb21c429e889124a1043e03682830cca014403486f5014e026c0ee810f04e6062411c8780831301b40c4805084ef350440c41dd90e2224477d851a8137026c034805104e650dc76f81dd00da0a0c33280a701363b7ca4d805100d221c42408efb0c8244842c4857921e60e0c11fc049060107a629a88c90ac1077611c8cb080e308f478c8070814f014414f806d00a201a437a858d00da09cc053805100d2062411c88fb107a3ffc442833f1f950626332828318fa05f60568ddc821f4f8411f807180e20b42083c53711920082053c06d00a201a437a858d01370144a1b806d04e601a437a86650506026c00d80fb01ea0b44a35812b109a32c204dc06d00a201a4090804904e6206c47d4071818202b2034c051023e01b433282830136029c38a863b00d20a746bb406980da1994141805100e221140538de100d2041c38a84530c763064a128d5c80d30144034809b00e2029c38a84530c7601b414188451bc20784139811f022e19942fb9347163e103c3ef8edf06de0dcc1ea8f55027a043c2db91090412221c17184bf18ed043e0368051013601c405387150c764d1c76f86650bee2c7c3ef8373023e103c34740a780da0a0c028807100d21994053863b086a114c0be8107212e087460c829d1a4d041e77082411eb230e40608824814f01c4034806d00a2047c08b828310a632ea038c09b00da09cc028811f0cca16cc083901f0e2a1994a1b80a700e1041e2d9811f00da1994141843708a60df2053d4370bfe002204dc06d00d2078402881170cca0a0c053809b108a448429a843508a6041c087829d1066349c05a800d027a07ac3e787e30f8a1f5c64287ca821f014408b806d0506029c04d912108a635ea053d4971f9a540c83b409b80a2047c08b806d0cca0a0c04d898d1b19026e028811700da1994141809b0c8210dc053829d106625ac69340a780a201b414186650136190418b8560813701b40348051023e045c33282830a7614e444589d91e06) (ReplayFast.packedGroup 6 0xb4c7518f1114be047422b863b111e228c22e869320de016499f820f0052031c03b820502ee3fc498883ae803301b47518ee3003207fa015c06d00d23a8c141805105a6297c332886d02620b340ad815d21da228c349906f267600ac1c1861b06fd00ae0368665050601a402882d314be3a8c062886d02620b340ad815d21da228c837933b0d26179c089811d06323814879802b0136187461640c581d601b403480c50cca01441698ea322d235340c3820d0b5a0e949fb8276830f04740c740eb80da0a0c034866500a20b4c7518a5f03de4fdc33040c580d201b40288ea3018a092c036886d0226047423882d30cca0a0c166815d030e227c75880eb0313222c10185ee830f01b433282831ea6222c075d3f701cf219447540c580da01a4751824b00da0144169828310da01a433282cd02b643b2034c06d018a0144073835729f604dc0348fb509e211ca073c06d00a20b4ca4c824101d60314036805105a6039c006857f04d9039e036805105a60a0c1338a5f01d608042cc81870cca03140c4821106560b2417981ed29360a9431d80e700ea0dcc03b820f24c600a430040e785a605dc7f881e301ce0f5494a42a58c82407c25b9423251613f404980c684cf01b4141805105a6297c07582010b32061c33280c503120844195820500b20dac7ee8267041e4b9416482bb0b9e1a4425c8389040e1e6c3884211823a2c3c2df90fc831303ac14f80eb03120034062806d00a20a0c1528f7d057e273c0c480c500da0a0c02880eb0cca0b4c15b82bf1106084215fd0ef1ede3f7215bc0eb0312003403680c500a215fc14f82a585a609b68d486c702e5099e1419121203d06260c48241853e03aa108c53504da156a0c4c06d00a20b4ca4c80eb018a01b41418189042200a400c84e32242083a108c0c500da01440c48d71259508062d180c4831303ac0628189005200642d1820e831301b402882d3050603ac33282c905ca35340628d7110b2115c22e837906d622cc0bb92e50392173c1838af681d70314036805110da11c4089827301d6080410e8edf0422062469c421180da014414180c508e221b408e80eb04e6080410e8edf065619942bc857f0bde19043498321010a4a541e9837507a10806036805106560b4c4368113023a11c43328283059207b41008283177618bc10185c283db3d6415d85fe81d70144036886d023a4b2c036805101d63b7c062886d023a09cc0f6818900a2031403680eb0e0e087c67441ed80da199414185790c82138c6b840eb80da0a0c02882d3018a21b408e92b702b603ac028806d10da047496540eb9ae236eca0a40c580da014416980c529f64eac1ab916d0cca0a0c09b83eb203a21b407585b304e63bf452f8363231e01dca1e8f97001103ae21d81fd22da48ec3e8912f2595031603680eb018a3d3c0f882be818b03142d980eb00da0a0c02882d314be199443690e1026207b41cd839703ee4cec8c780ab03d107b6036805101d609cc062886d0b6645b4215413190da047433281310d8e1a549db87d503f504c61698283058a0fac3ea93d6818b03ac036828300a20b4c52f866504223d3c1059169041a0b149db80b7018a04c434d8833111607b42208640842301b402882d301d60a0c332886d08e20474089817d24763d4c51f929483ef02dc10d834a82fb07f444580b7044503ae028817d01d60a7c2d9806d0cca0a0c16982cd02ba543a075c06d0cca0a0c02882d3059a05f40ae81191a9a09cc0fb8a3f01d6082c4ec8e4d041601b433282830aaa15642f7837f015602e4a78842881d707dc028817d023201b416986651a9a03ac713855c81d701b402882d302fa199414182cd03ee28fc139815b02ba046408e8a5f1a9a061c16482f301d608446ff94f10832125a108c06d0cca0a0c02882d305920bcc12082730aa6190410185c30403219472540eba9a600844b28a3306ea50dc07580c704ce0e8c10041f780da0144169866505060b340be815d023204746a681f7041609b44ec838300a205f408c806d05a619946a6828303ee082c4ec811d04da0b2417982cd02ba297c2aa864106fe138c41792ca83ef01b402882d304e6199414182cd02fa057408c811d1a9a3d4c29b888b0a720214708855324de50520f4c077013505f6028806d02fa16cc169949882fb07a4036805105a60a0c139886d0cca3534105820d03ee08446b9817d04ee0a0644585ee84ef2194738417d80da0844141866500a20b4c6a6886d041608340fb8d7303d2297c0c385550bde021434e8865100605f2108c06d0506199402882d31a9a21b40f482c905e609b4108827725950846436820d041608444459425282909de03686650506155432084e31d6d09b62ab8e0483ef534c3e441e980a201b44368665050607a46d78b0f0aae43f20f4c06d00a221b47b790ef0b6601b402882d3050621b4139866505920bcc788820514be35340c3820f203e07dc0f481ff04ee1a4c19087e90a0a02540f183f104d909de036805105a60a0c52f866505920bcc43690ef03d207fc2d98273040a35340c3933f0c1202cc72f83f3012a09b6807845d1ce20c9496c86810aa22dec8d941ff841e00a43328eb683d30144036886d21de083c0fb866505a60a0c76382c905e63c446a6885916310626042800880d3373c965405180a201b42c280690311)) (q (ReplayFast.packedGroup 6 0x5f414b802101ce19bc00c8131030e43543d48729131227ea0c3c66f003219dc3cf8f991da627da0bec05101ce19bc19f917302fa061c09885ad264a090c0a181890ed21ea439492951aca041a0c4c01904723f54004418780a219bc00c80e702fa0cfc1418537216e1b441ba8791230626540598a8d252905f602880e7067e19bc00c818702624a5c19b866f003218ec952817d15ad061e29b90b70da20de413988eb22da085410d8e9a82fb43543cf8ed302562b444ce93150969050e337801915ad04c633780190189043e29d853905a621b42388113069605f46ec410786060bac2ee40e7868635ec1a1907100a232e41a18d49023e045c33780190ac20a0c31a888b02fa02d4a7291928137073448a40518cde013400f83bb00290136a698014803f007c00c80510ed2013435340698d4e1da2028d0dd15ae192c33987a90e5253ec351404d94e63a7a014d0b700421b441bc82731859007e0148ad5009a00a400f863f003250d456382f905b637dc1048c94809b00a456a801f0c7a0d342b04029803200a456b87690f5226d4a1f40498bca169c94d40298052007c31f82908053007c14382850c7a18e400c801500a200a4514804d00923224a2c85a72ab1013600f8285002a006402880290c7201344c08c890bca2adc1b7809a809b007c142863d002a0064028802914520b6c17c8287044a2904681804d1cee01a465a83c3033a11444c9406998523e3c616404d90de01340834051803e0a5416d8d5303a5007e00f806915a9007e034801f005a006400a80e700a2043a073c0690032039c94a8ad7142610847af40e7802a039c0954119968e489459f408f85b60a82034c01f005a045c21c82a117b20b6a00fc01f15aa007c00c8795136a4b3a028c5a7156d00a616d82f904e626d4722401f805250dc00f8019023a04fc034818700a204640a182f905b62b1c65a8d5528ba023c46b8cd512f104664fe8b0b149604c408c40518312007c02880148313007c014818900d1063ea6a8a7a831310d408e82db04e600545798c2d1c9a0de488941878b4642dc943833b1bdd050e508898f120a2ae45508a7f024a082408cc08f18fd01a600f802900d2047400c82f905b604645638aeb041237da08cc01500a20b6c17c8273140a3912034c01f005201a42d191048053007c00c802902322b52098c209178d046600a8051021f1e544da929515ae284c56987b121923e9426990c280a3169c2f2853d0c4a53dc94e8dca80530a8416d8c8309ee00643ca88cc803f014400c866d0052043c00f801905f2290414d8df70412266a024c1210dea0124083c22505b60be45208c3f1bed031656b8ad322522b4200fc0190cda00a402882f9020e005456380c5264a0a0400f805707563c52083c0190cda00a4028810f020e0e8401090b702320dd4140818904760e346d684e909d9043e08f8daf0cf23632028c0290542014456a8019054200a4028879501d7290496740e795aa26d45e18ad6818b09cc30289291cb5014664182da80530144014828c81374fbc314402980a200a400c866d01360314073811904fa19e409840e780320484210804900ae248a062c029003219b42d98273080e43d406281190cf219043ea89d91c9a05ac1c140c584e616cc16d8e4c8137006402880290cda047408f809b018a190433c90aa818b006418b86748137047416d811f286e006433685b3155219e43208437062e0df2028c029003219b40288069823e222c6e98560805301a41468069003219b452a8195005101a6095809b00d2039c15082db08ae117431d80c502862a940ed8bff01d5039e0738225288607f42e480eb802a13da04dc0190cda516403480e701d6026c08781318c8211143ea91a11451043e07585450b824fbc670409b85420b6c22b845d0c76026a075cee127ea338204dc0c502862a940ed809b0ad2097467040e782560a844dd845c818b0764a8581c51549026e0a18aa51e46076c2f480c680d3006433690ef00a300a4203402b815e4caa014c5371ea50066034810f00da0144169801929f6407414181370cca0fac014843b1ace4b2a00cc069021e00ac0368665018a0a0c04d805100d200641698ea322d2205416482e5161e03ac8f5809c813701b402880690032031401585990cca0a0c1698ea314be205c04d859d053e012c7918176805701b4332828300d2006462e933b1d4601441698a5f01ce463c0158077084a0dfa015c06d0cca01a400c828300a211c4436811301361684062811d005603ae04e8d95134e291410484cb180a0bc2015c05100da199400c886d023a168404e805100da0a0c1698a5f00d23a8c332801918ba039c8c7886d023a031499d8223005200c487981e9084a11c4089809b0b4200ac30e922723d500ae31485cf0055039e036805105a619941418069003221b42d0811d18ba4cec16482cd02ba03ac1c1837f1bbe188407340eb80a201b4436866505060b4c166815d02b601a400c84710226026c7588a5f21c21684062811d063243cc449834b040646d429584bb079203ac04e8d95134e08242c8819b1b2503ae1238df88137179c2e888110b8e12b4320402b965a081c3889187084e1e8200cc0c500d201b40288665050600ac2cc8e130032026c222864103ea0bdc37588348137014403480c50056006403686650506) (q (ReplayFast.packedGroup 6 0x62178c2f1062a0c8c2ad85ab00310bc61d4931f07f21a6209fc141027e02bc82942ed82aa05645f342e98826092a171c14f02a230520fbc63103ee1e4a16ec76d0e123cac1e1824c859b08dc48242cb87b20ecc3d242c98db21cdc23383e72a22478a162c1571cc6054466642bf97d6332c15f8c7502aa2fba15fcccb17be2f8205ec5f308ca34cc05e8bf485772c9c68b405ba026016a15bc37f0a420fec99d42a5a89e24aa150c6590d95052e8e18cd102ae052c5fc42958e760304774429198c6510c794428d80ba018c620428b9c8a38dc16e8d80850f0c5c1bf42859c320f9c7104281a7ee022445f884b048e0bac71c4247aa0222e211cc08b03f702246be88b8806707ec02a820b00661eba0fdc2830542082c1068033057904e6141865f047207ec1418246806718ec29c8032820f135c08340338cd6217409c8032822b52341af8114845319ac114427f8c9a219a13ecebb0c8109de20a85210d8a419c10e850c84d34974134426d899e13142688b3d1732445457e4269882a319c19f8fac84cf14dc6ac425d8c0a24a473a424b8ad2188a11cc2830472091e150859904874f747a7916905960906060813c847716c433e42138a564f6a0fdc213022e20240fd93dc84731bd4109c21327ae34bc9ee421385960b2410980ac846340cc67d42298516507a10ec0b30732103480742118f6632620f3c7e103cd07be26584bf091a26e20f3c1ef03ce28da107d4c700cd070e09b8cad06ca08a46348efd24d6070c10e84ef0462031c03a8a78832b174c6e041439796171a075c39d006503661ba8e8e80db0dd422a40698cde01b407580d900d2084410740d98cde01b406c864b03290366075866f00da25ec2628a4e80d303ac00a81430a7a19bc03680d900d2356487f85cf0f2a19cc3d087a70e321aa411c878b0c2a2b12107c66f00da036433987a70d521e8438c876d00d200540a1853d015208d46ac85cf01d6083c9d382390f16133c4c842398c2a29c2075c0eb0c8a19bc0368195940a4b3a075c015028614f4337806d00d2356407585cf086a26d417d41438cde01b40a180d9261e19cc3d487290f421db400a8069032a08e4a0c90b88473008429592c6832b48945344143832a19bc03680d9261e19cc3d4872900d208e49be814284730054010863b21b2134c3d88a0309963a7a0cac069082a19bc036930f0ce61e7c769819505de48c486090c8832b0654337806d01b24c3c33987a90e521e9c3548a0b1a510656034866f00da036400a80210c76436426987b1222a26d206cc069002a3edc0ca866f00da03644f0866f00da4c3c33987a90e524df411c81958cde01b406c8069032a1f04034866f00da065498786730f521ca406c937d144d046674e856b1c55036600a8069073e51f406c8069002a19bc0369115261e19cc3cf8ed30f421db42a4823904463c7c08c42398cde01b498786730f521ca43d0876d244a0c244b981d114a5088e9348b89246108562698c908423192c52b84cb12f5083e21a839f0e3e5184192802d04d2152a0cac33d0329050e13f84cb0285080e1cf843520720cf486794490382142a0fec1fd097e13144ee41fd971a132c4e84143897e25b206cc41b073e0f447899021201e036454940eb9ab243642e793b280d319bc03680eb25ae29f4034410789b226e2075c01f020e19bc00c80eb1446269456b864b098a19cc57787a10eda050a075c01f0cde006432287690f421db40758143159e0bbc9674143840a1fc42a84107803e4a8c337801903fa081408381431ff64374325820e828719bc00c82050c8a1da43d0876d0aa20c9422e829d0405041e00f8205028619143b487a10eda15441de810683fb007c951866f003208140fe8299053e43a43ca820385f219cc26887a11d3e1db465a83c30aa107f600a801f040a4aec024899c820f3e94569409ba2323a0c3b5401f800a007c337801915fe1da43d48ca9094d007e101801f197219bc00c810703fa084448a809b09520c2431692488423080c00f8cb9020e1da43d487290f421c2410894f51f25084695588f28407041c101866f00322b5c3b487a9099e1ca47cf8a748407041c0fec97d0cde006410089a4820f080c26184d1003e32e433780190506041c46c89d504124aec25481fd13e1041e3b487a90e521e843b681070fe23caa107cfa5077a452a101c66f003213442668ad712fe08063b481ff99521ea20fec52b0cd236ba00fc1fd03fe192c33987a90e5219bc036937d003d07fe337806d12ce288c5098acf0ed2320c3d489ff195e237200fc8610cde007a0fec66f0032134433781fd0c9619cc3d4872926fa204c00f41fd8cde1fd400f41f7846a4eba0f7c7e1132d07b6418871683d3169c58e41e7897e0ba20edc43703cd0766a19801883a7168c721407f835a01fa0cad1130ce904e609c83ea831320842944187843a0b420bed4a12202444c18a8dee821f21f45a840e7842e2d1a028c5130c2500a621f8663274249da010c39f1ab2220430683f3201d001673780e700a219bc00c8021021e4a5c91d81310cde00640288021021e0b4c2b0833710da4a5c01481f722da0012010c05101ce19bc00c817d00420a5c0c38791026219ac91d863b03121914339879f0f523b4c3948b091d1a27ea0c4c66f00323ef4953879f1da61f047468b08830f) (ReplayFast.packedGroup 6 0xd8c70c43d3a9821adc3a983d287cf31b416343d3877e1e921e0cceb194239347ab950e877f03241d883c0876f33ac163cf6d1941077e28b913b2ad1067e70f819f1c3a388c0ef82c71c2e444c1df8e1906fe0edc1e7c46507a6057469d43bf828e0dcc60f94c10d6e1d4c1df82cb1c36514c241857d076238941ef87a4876f0b1c8898e1703be388c70f819f1c3a111c0a383b71c320dcc60f94c10d6a1d7424e83bf8a3a14546ce8e2107f63bd21dbc2c71c2e387c0cf8e1d088e051c1a88d4506fe1cf43ae849d0a3a14546ce8e2102ce0f3a163c1df1c46387c0cf8e1d088e032419e833506f20dac60f8e190776083e0a38ceb0d6a1adc3788753041e11842328e211a76467c6ce851d18da40dc6c183b50602386a107c14719d61ad43ae86af0db20eb424e8e1b0a3a14546ce8e21233e0c041db8d3a83bf067c71182c71c3240e422f8e1f1c3a111c0a380c90bd632841078e17066a0de460f91bb075a3c143ae8e1b093a147428a8d9d1c4206ec18081df1b06056c6358d3a841f351402083bf041d0b1e81c8e1d088e051c064837306d6307c70b9113007a530424185eb0d62386c649872f058d0f4e23084651c423c1c69d43cf837651521e1d4c107660c3462b86b087830efc1ddc5eb1941067e1de83c120e2444c0cf84471c3e386c711837b06de307c70c83bb1c420fc428286a11c0d0f060cf83ed077a444c9ef8454877b0dd471143bb861e051c23086cd075a36743018ca0833f067c1d5ce19065b0dbc71142c7861a0cba0cfce1f0762111c0a383ab1b3a0cf470b845522260c2c21986cd1c42102c282819f038e07040e282c71b0634ec079846502521b6c371872f0ebe0cb4034849e876f31ac6c143ab867a0eaa1d7c465075b3f2467543ab9c3e051c70b8455222610cc77b8607233e38846c18d3b08c62a5466743a39dd600621cdce1d071b0dec711426384c60fe47ef435d81923fd218fc0cf1f3a02420a3ce07028a051c18f8d9c86770f7c1ee8e2510e638820a3c14501920cec60f835d1a76051c7ba8cf686fb0efc360435d86ba33dc0aa8e1e86bb0cec60f80c900f106be0cc81ae86a71d1c6c140c981920e32111c3d91c35032605580b306fa02c40648d9d1086381a064c3a3183e00dc70f837d0446387428e956902b21ac435a86b70d761bc43a98c6d1b060d7470b80c907620ed41cd40c98446387406480af23be02442028cf707b20d4a1aec3a3183e387c01b95690d6e1d4c35886bb0446387428e837d015e0efc81382cb23be0d720d7c1af19ed00d60c984a5006a360a1d4cd83073751c470d437d84463874710837d0a2a387a1bece2106fa32841cd8d9d01ca381a1d2c3791c450e6e1d282231c3a0f74064839b0e9e0f04202439b806e1acc1cd43a5983e0e8e0708e06873755a470f439986da307a1cbc3631c2d0e36650837d81b6381a1b1c36b1c450d7e1b98e2286bb33dc1a9ce1b035f064c0d78d82869b48cc6c14345a1c2360a19dc1591c3d088e0748e06840f1dbc91242018caa0bbc2eb930081ff45c491240518ba60144982409d84024a54965809d151e3c5c177833b0446081c18187230e3203fca70433b8f7a1ca404e8a8f04024df478b422f9066001204ed295013a1c44117925d1659027696592950032082404e8b3104023c5ca7091c7180a1ab42a68cfd040d027604e871110a221ec596822f84023c5c28494e0813b4a5496585bb040e21441008069013a1694596822f29c10ce62e188968403538479b820086430b542d4867c8403027400c8201151d084e887894683ef2af419089ef1e6207dc1028209177a3f342678b4483ef0bac4f782131f3e1c8c39087090e323b4c9ff8bc903ee0ce45d8870913562c043b684cf049a2d14046910b064a0d242a78bbc8673132c4f742139f3e1c8c38493ff17921c8476982eb0d0a22d41398249046a093404682130a6e228481585cf20364c049348c87193e1ebc53342139f3e1c8c3848bcd049208d49ff8bc90e4e1aa43b68bbd0c2a084c2a6432b803224a2190c01917a10c761758500817b02f4475405b80b6323218bc8e511ba100c47643018962499217bcff3247e10547a342f58c8e3304953408181024112179c4a50a05061608e818508ad0bc6a2c88a084e308ac2b7424b853200120c3c2731c0d061631b9102825f18fc31b81868207022c0c2926102060eb41d380b30186092a081c1850c56498417982f10116040c8fc84b304e204bc96f853500b2225c3d193f107520fe42cb412f84e2040c17a8f6124c20bdc25790e1025d0bde82893e7075104be2ab915124c20bc49f383a9025e4fcc1ae8f23053205c4672800b1cf90bd6257916b05e90006000807284e306142ae91970c45040e138855d0116040c2f184b684e3498431d8537263e12da081c4b100fa040c179818505e2022c3118fa9232e156c18a805916d60a7c4198271282e11dc6f142f381162f8a0c2c08b07da0c0429b90b720a246ac18a8059030a178c5b54185860214dc82890b705e6082c31b83ed2356022c45884b7030a0bda180d28919864bda179c2f30a6e022c17bd4f71b2d0bce1f69051235642dc29b807d05e203040e284fb05e618942f282f706020c1e14c86828603016418a808b11290bde060916905eb0a6416342f3a16e14dc30f8f110b910bc6178857b0cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x57670e8e1907b6387c30881470192388428a95150812307c3a582c902ba34ea0bbc3db006a33dc01f831f076a386c1d880cf028e14746ba87510de2075c63681a71b060c047104175806a33dc0cc8519006d059e01a8cf7032e03c435786e5030206b40d58e211c2a0fdc4208e0682bb0584161415b9a76056c369803519ee03bc0cc814706ee385c80c8e1e82b700d467b86bd23be0ee40ad4129806a33dc0c880f1028e387c0949019183e056e1bb8e16825b032445e83ed006a33dc374817f1c0e21241308822825300d467b81a10e9a387406886a51c2e141c25287468227068401a8cf701e234ec0898c1f01a2391c35286e91c2e0604090c4a50a0d044e01a8d3b19ee03c40a383771c2e406436786d9227e03ee1b88e1881ef118470f404186c6010203cc03519ee051c0e281bb038234ec6ce8d8303221d9202bd4c11f760b2a020c03519ee010469d80ef1c2e387470f814706be015660f94c10d623d6c90f4041808206dc7e78e171c3a143c0a38c1f29821adc1c387530596386ca2985a7030d01066ce8e171c3e00d467b844f00820d7c0bb4041806a33dc0a393eb118e06446c140358192067c02b8e17008234ec07a80351c3a0efc02a920901f50156838919f0a5100d601a8e1900aa0dc41b783c080ab03240cf84150bd6328435a86f1008234ec287814700aa367463684af1b0501560db815b0a3e38b2020c0351c32387c0cf850f028e032402080f71b06015403c8e1d06de0f0435786b50db21bc47728e21082a147c2f58d9d18da328203cc055183e010407b8d83006a386402b8e17028e0f4ca6083df0d5e389436c908308be31aa02ac0410192044c7ba404180aa360c0d480790242307c6ce80351c32015c70b819f0a1e051c06483711c3a0efc06a8f6d194201040c9902c8243367402b8e171c3e067c28781470192019c35a86f107cd01e602b8e17033e032403c8e210a3e38741df8f8b01f7307c19d82c680f301546c18e1f028e03247728f050d6a01e47bc8c1e80f3051c1d44055a11e480471081b11c3e118c09180351c32015c70b819f0a1e051c6ce852706e2307c0ba803d00ce077c35786b50db21d74096849d0546111c00a8121031a224402a801e80cf00f4ab4403580ae387c0cf850f028e00d4223845501f6019c69d846528d21d6439b86d9059234d46358e21069a386a033c19f006a015c22a80fb222641c42238e170616387c28781470192467c92d8d9d1b061b34710912b02ba307c01e80d100e61ac435a872f0de2019c63683b1077500d606482c7006a067c03c84151c3900d670f80571c2e051c06485eb194204a470d83b902ce34ec9048c1f191633ac1d686af08be1184395919f1c4231646ce81c50069059e0948e1b07c203242f58ca100ae385c1dc8e1f028e119481a8fc50e7a12947828c6b1ad6360a094c0c90bd6328403c8e1d06a2387c0cf850f028e059c69d846502520a1428f8d9d034649046c141a39d9231b20b3c0791c3a387c02b8e17033e051c9048c1f19d61abc39b8ccf1c42147c0e28c3d1b3a06bc20541299c3e015c70b819f0a1e051c23290350e7a3c143b18c6b1b0603dc9198e210362103c27040799c3e015c70b819f0a1e03241ed83bf019e0f4c2028c1f0e9e01e47bd8dab1a75015e70f819f0a1e051c1b18e19025238741e58ca100ae386c0b38c1f19d60eb435a846108ca1bc47108d3b0a3e07146ce8c6d0689059e09483771c39015e0948e1d06ee307c18a83c51986022c1e58ca106c6386402b8e1f028e33ac35786b50db21bc43ae8167088e0d3c1ba90b7106603d407b8d3b1b06119463541679c3e067c287814728d2127469d845f08c203d48cf8e212466107a094c3631c32387c0a380c907b6083c3a7874b0d660edc70d8333194233ac60f80791eea059c69d8d9d08ca068c0944333879217aa107c3631c32083c1998e1f07b6100402b819f0a1e051c1aa8c1f01a610641e784051942386c1d88ceb069e1ad41c286f10eba156400f84a108be11842328e211a760c048cf841f9b0631b46ce43558802067c0648f7502ce14a2199ce1f07b6032418a88711c360edc3a783cf183e059c1998d9d21520d5481b43cf833e143c069841906aa10121dbce1f028e3dec3598d3508be0f3c60f83a999d60ea2107c0c9041e00bc18a81db1c3642a465083b506760e9460f420f888e38640a380c9083e0e9460f83b701a6387c1ed819f0a1e10642028ca10762083a20fc453088e386470f83db0802067c287814708be12743ac875b0e6e1d3c69a8e1b084a139c20f4425a452149a20fc3f724ca46b41d88ca1019e101219dc14719d61adc3a986b50de2032c0cf850f080a0f741ec8e211c3648cc0458d831c0e31b419d8d9c88330f2c70e80c90bd6067c28780d30445103e252818c876f1d3c35983b687a7067c287814707a510361bb8c1e84470ec41e48223080900de065814719d600dc35a8e210de2343a205cd830082067c2878147080e41846458ceb0762387470d86b507da1bc46368d9d0a3e1bdc8cf866b291e4ff4241847a880f33ac0658fa2833f067c04e43a987523282201c3b10772426c65043c1983e051c1e043f1879632821aac3b5194104a639b86d906aa004409443a981923db201bc0d5028e00dc67586b10d6a1aec3788091226a31b41d883a887d7) (ReplayFast.packedGroup 6 0x385a000c007001e387428c80d50082386c1f1803519ee000470b8043061a0ecc202874f0e62229470f400187d6003c0008ca1000e387428c80d50082386c064830f0026385c70f84610e6a3dec00840138082386c1878007001e387428c80d507c60ecc202874f00263dec39a40118e9e0152007ce1f0082386c041800f1c2e001c1f181a70022019c60f803519ee113c186814706e21b3470c401381ee001a008c011000e0cb407b8e18802302840088c1f006a33dc0078e170086001c0a380730d6a1d7470f8517225900460208e1b001e385c1868007006a33dc0a383711c32182c70f400f801e00fc6c18087002206f420680411c36001c1f181a7006a33dc0a380c900ba00e406880730d5e1ad439b872b00261bc412781d7018e0fcc1f78e251c320c3c69a946709aa177c1c94011800e00d467b81471a76011c60f803901a201cc35782c90021011e0208e1b02b60fc201fc0070082386c01a8cf709561d1c206400f806a33dc0cc83f0800f010470d800707c20f6470c8e1d001e0da470b400f9c42010470d800707b238741f28e251c3e00d467b803f183e00e4ab486b10e5e113c186832f07720e2c6508747010a360c0e0800f1c0d00fe0208e1b000e0f8470c83d906e23872003c0071c4a011c70a81a51c3e38840208e1b010600d467b80c900a6307c01c80d12ad2018c35a82570de22fcc01f80790382328428e8d831c3a064435283cb1c2d014e0038e25019200fc7c08ca0807f00046888e06800f011c70a81a51c3e010470d8083006a33dc12d80071c2e014c650803f019a0004206806380ba018a029c0471c2a096c0d28e1f0082386c041803519ee014c60f805d00720344031cf6b2ad1014e0038e17008e385412d8e1f06da3864031805300bf0f2c70e40538082386c04180c901aa1474029947a80ab088c8544007808e385412d81a51c3e010470d8083006a33dc0a3844f00ce307c03e805f000e34ec0408ca100aa010470d830d006a33dc0218147065e1cb4399872b0daa0e3c08684a50322496c6c140818772308a03ec0411c36020c70f80471c2a069412d8067183e01f406a839a80fb010470d8083034a096c0338c1f061a00d467b844f00863dfc3988403065d019e02e80d11ed6019a02ac3b12135011e0238e0704c23ec471140479c3e010470d803519ee051c0648e1d0002035428e8ca1008e307c01c80572ad2385c35b805380a61d4c1118096808f00046508e1f1c3a38840208e1b006a33dc0238e19074a385c1d980810766229a023c0c9010a071c1fd80c704c2381a000c03519ee06640004041806a33dc03e8ca101320f2470b83c71c3a01046c180f10192025401a8cf71c3e051c0238054813301f465080c901310106020810a81031cc43a790368083020470e807d19420e247c78c1f01a60102040c07d19420f1c90c407d9c3e00d467b8147007e01f46ce80cd033203ec0008e2107da02046c184b10a0e385c2278c3d1a7603bc32b8c230a1e0ec48fc82590cc63c3a040c07d1b3a03ec710803519ee06640008e1f01e2068408981c5025a1b4c3a481291c2e1bb428386e70aed01f670f808b006a33dc0a3815d183e032c675807d1b06065c35281670002048470b407d82ba307c0a38e1f00fa386467586b50eba1ac439786af0e6e0e240408e21006a33dc25881350a0e3bdc70b845f089e0c2c81a8359093e0cc41f482f480fb0e240ae80811c4206ec60f807d1b0612c40c5407d863600d467b819700f905761c68135806a33dc0ce8000821738842588fc081f70e24040803519ee387c0a380cd034e066428b800103ae0ddc3778e171ef6333c07d4081983e032c020ce1f1c36022c01a8cf7183e00e402e81470192020470e851507ba01cc35786b50d6e1cdc36c87430eba1d4c66984051a760ec40ae81351c2e113c667849d1c32117c942848328a616d42529101070e15942be810b1c4a031c127944b09ba0104435878482bb145470d803519ee051c1fa8e1908c2113424e41359c3e020470e8515183e0f740a3803519ee00e403986b70ea610141d891ab094a307c70f8e1d006a33dc0a3803900e61abc3b087370a2a0f74a8a83631c32118439a835b09c2137c18881b304fd042e01a8cf7036e06f41a98d9c810300d467b8c1f0072051c03986af0e6e0ef470f8e17199e0eaa01bcfc900e500461b48e188003381c01b8c1f002204d402c803519ee042c0788d83010e03bc69d800701da000470e80cf007e051c064840719d60ec41da86b31c360c54437830103e6388470183dd02ea36741318fc71c4a38540d98080826b000404680c910ea4e64703410b806a33dc01f8147006e307c0858cea806f0e94008ce1d1c2e051c01a8cf71c3e409c35e86d3019e113c80c801106f9000670e80cf006a33dc01f81471c3e000470b844f204e0df435e8011026900063088e1d006a33dc01f80011c360ed41ec831e8003000470f86111c3a00d467b803f028e00dc710851507ba54541cc40378002387c70e815d1b3a147401b839882bb0004189839900fb022c01a8cf7007e051c67584070762120c18084a502ce360a000ce1f0c223874067803519ee00fc04681471c320f6c18f83b1076a386c045831502ee36740ae830100fa51bc98f8d8308ae12940c08c1f02ce00020c0c31503720bf40bfc5ad0205)) (q (ReplayFast.packedGroup 6 0x3cfc17b40838a82352a013c1c5004d000e2fc8002810319342b6407f83a635ea03ed3d51e5e318203dc2731c8901e62b28217294e38aa03bc2ef260101d633987a10f4e1c24354824903061852033c3371fb5018e1a4882d1b3500e681c803880c3018c03380611559019e031809d222e2acc00c94d9031e080c00a406380c62acc00c8ab50ed21e843d487090e52019c5568005040a0c24126819b1309019e0318ab300322ad43b487a90e52261410492ab0025018e16a865f0476019c5568ab104e6082472685a9155e018c2c98ab480cf0b5432f823b0b5e5262031cab1238e491a030c061140e3cfc55980190c9619cc55a8bd70f5101865038c11155d00ee157881509d600ec25c84b5036a18dc365403b89d600ec9548018807713ac1fc8061007602bc150801880771efc27586fb00764504a23406189d633b400c405f8a6e16e202bc34300ad01761418dae80af168c82840558a5a085c2b88465054d010e02190ec80a70afc14d81ea809b18dc31f84390485012e9f4855c808f08dc18e40438b5a431428f887f27ee18aa020d3f11b1100e688a8276806f2d7c42c403581ba0d2408d81db24de025493a806e8067085c000402f92ee175c4b9402788de5192009c7a10f4e1ea43b6870905ba1bfc3948f2b049a08cc184803d0336101a004c02707ae0024019802700020a8c003845f010e022403d8085011632fc6238e411d12362c0658251005e004c6ad8e93035203cc75f402f826e001c01383d7005e00040448e4104a2311c0428cbf0196021c6c5808b1d12534c0308ff308be004c01b82391afa11d43f18e8f1d22126403f4013a9a602e405b802707ae3fcc009402f81163a240428cbf29a602e404488af1c9a35f4405909910b60ed474540278012001c22f81f1004e15941b2832705460a340178087011202140458cbf188e39047448e851b16032ca3383e10e7a3dec78291a31ab60b0473e81ab278100be0138535001207c43d78326804f002490e9169016e00ca004c0091d6a001c85b928f004e0274210929b29663eba013cff3003100267378008801f225c8d34009801242dc7f98005065500267f990b704e600e473a4007800e003c0138085011220ec0044027800e009c017836d006a0594718855c806b001c01782c301c242dc00780051fe60064a15910d04b900be003856280534f0c1684027800e009c03a85630aba0db46fe888a804f001c01382c30ac5009e0708e4c801f001c7f98297252e0db41a3863d1c62003c4459421026603d4047400f800e0a5c94b836d1c6202240138085001e05948ed40138032183a003c00d1fe6004c00394d3005d001e0148337000e20ca014c0131fe600d401440398032181201ad051001a00be00c835705f201341404029800e012c7364013800e012c7b280ab1116156c003804b1eca02ac19b8832800f00341eb804b1fe6004c1b6833f0686155c0148035007e01040178f6505b61834003402f9fe600341eb8013067e0d0c2ab803500820db4014804b007e0ddc22f813300ee11f48a18639005e050c3028cdf0086001c3028015001a3f648548038808705ac003402f826600bc013802d07ee46ac18080428083012c1b6803f00520ddc0178027005a07dc00a8041026611f48a18143060218e41fb91ab00870d2c7c3404183ee00540258f651e1a453416d80b3132a392c16784e70a4d00fe013802d1ad100e6494847f00723ae468f82211991001e01b8006807338bc762856b1d6500de7998e92806b004c07e801306da155c014833f06ee10fc0178027005a00341eb8ff3026601dca45847d228600d401b834b282d00de0e083010ad2436a01ac01503ee0a6400680071e663a4c1ff8fae802700bc013802d0532004c099803521f638c477c8037069605c201bc371004e21fa01acff300323fcc00683d7053208a4828801504e60972009c00d053208a41eb804b1fe63d9478680e320a200649dd8627002a24a4727401181ce28d2007c5630aba0d1c16180ab111500060008397006a33dc70f844f028e001c60f80411c36000401c83c3065a3872003c35f0003004c0038e19000236740208e1b006a33dc0a3800f1c3a00447778c1f0072034c01b4011801e38740098e190082386c28780111f1e328406783b51dcd00460078e1d0082386c70c83e10022307a007c013000e38640008d9d0082386c01a8cf7028e00fc2878e1f001e058460f83ad194234d41e5873d1c2e1d74896403f802600046ce80070082386c70c830f006a33dc0a380c91dde307c01c8e1f075a328469a80a307961cf43978e170eba229c22783b1093e4a4c00f40138002367400381b70192078c70c8e1f08c238840008d9d000e010470d83e10a1e147c70e8011183e05840074011800236740208e1b006a33dc0a3803901a6015c0398e170d6e1d4c20283b1076a31bc650400f80020d746ce40079c3234ec45d80411c36386469d80071a6a00d467b80ef0082386c18783e1028e032439c873d0e8a3c141c894cf23c631aca6182a31c42360c70a8087106e09ec8b74007806a33dc69d80411c3638641f081470762001c70b83b91942426c60f88bb008640d439e87411e0a1adc04f93e4800f34ec0038e1d1c32003c650840d0082386c0a383af1c3d003e02f80078762010470d80011b3a0ed41d98ca118de) (q (ReplayFast.packedGroup 6 0x3e4202ac45f0e1a136402a40c5844e02f204fccb728be148a02ec3fb20d616a477f4059980205646984057864a115404e403596ea0bac54c401380ae004c01a805900ba1224324809f22920c9400c805d0c9219cc3d087a70d5204ac3e087ad032a270a04fcb23098a26c202cc0350026015c02c84910c9219cc3d0876d018a027c4cf844911a5031624884c5018a267c224893a818b192433987a10eda027e3fc82050d8a007a02cc01300ae016426884c50d8a2b6202cc01300ae26e426186c50fed00d6009803500ba027c4dc89bd098601643fb409f80ba13442628ad900b22d5a02ec479161900d601a801300ae1244244805d09a2131404f841d159249740218b2102de2c9204fc6c5098a13447ae94ff1211017602e88cb139653fc4d4405d8986017420e899324ba010c4d7816f1365017626186c51ed253fc462405983b6540ca4b8439045d00d60098057133e0164248848900ba13144f189b1006a234a02ec8e3172901664e084c516b5004e02c84910c92004c8809113222a0c941a1805d22920474486405d99062442009c0590c92122402b803b00262b5c5a686730f421db402e94a3167d01763bf804318ce49745a8838922f63e62009c05900ae00ec009805d1336010c062405d8912017402b809f01962cdc89481ed2011032e021925d22522d0a04fc5db0a6619243b48eab0f4e118495e405d80ae2ce4568804324ba2d249938b408027016424887690412004a02cc0570076032c02c839500ba020432287690f421dfc04f9397229244a41928b1728fe07b41c4929f1625027e4e084cf162902064e384cf1635017600f8ad115ae08142978d1480b3016402b805d082a49740ee83d480bb015c02180cb0076031202cc0570086032c01d833f0189015e02c801900ad0166065809c80af015c0f789e11d564bbc0f3809d0bb6174c15581fd0b4e3a6202bc09d0a22079c4f092ef0b7a191433987a70f3e44a43bd8ed304ca020474c85a70555015626a89d480473ffc06f82c307a900661d182990032196402a81d9074619ec02c82d50076143c337809f088e2a7c82a85a900ba015c546837b06ea0dbc20880cf08aa4f7c01140578032015404f8a9f074619640ec867b0b52017416a9055088e016401d850f00ae19bc05580b1015e02cc06e829300623ba406f8ed9074e008e47585f3017a126c3ac87371a6a008a04fc0190cb2027c33d40cf8032196433d909d20923ca2066c75f0dad027e04f801907460b5441f8054813f01540ec809f01930dec69e409f8746006402a81d905aa0a6c32c805704e6207402c803b11d6246403cc2c51a7d016600c83a305aa3cfc1484055803250cc00c8eeb0536015422e809c80ab0064775829b00323cdc32c8079103a40a41b583790b520a4499b805703c20afc02a80c900b224cc476809f12ad03264a6892d11ce027e10b8d231b4611946cf405980aa0324102801920520de479b865900f220740f082bf06ea0dac19285a90522015c2a8876d0f1a016404f8859013901666ea8dd11b4234ac23286170ad624ba02ac0190cb23bac064828f06320164102902906f23cdc03c881d03c20afc1ba83250b524cdc02b821322120a942a8876b0eda1c3c3ba878d00aa027442c809f1cd631546898f5701a204440cc8cc6813f15443b98701121e3b2c18b405580aa147430c405580323cdc34281cb11ca027c32a80548193006481483791e6e196403c881d03c20afc1b585a9052203242db80bd0549032602b827280f30064814836b06f23cdc2d48291266e015c32c921500f206fc13981e10b6e44241048d7f182e1e5c678407980320a6477540579daa0062028c70929e900de01b8f3f11fe01444838f3711b6002c17c91d5120616c403c40518192018401d88f9006e3cfc028805711ea017426188f280bb0cf422e8415047e125a02bc0c900c200ec0674051806e032403087cb0f9900de02889030032241c06980d50bae23fc29e80570cd2038447a803700ba23e201bc0e111ea033447b8019006e241a070c0d300a2240c00c890701aa175c47f853d0b9e13344798d59019f130447c403789b62414067879f1da600644838f3b05ca015c028890301aa175c47f85cf0eaa033447b86450f9610c425f806101ce038401b40e78512438a01bc82d191e00dc00f40e1a5ca11ac09740dd998a425202bc90500ae01a447e40d380a2240c00c8907120a44a4480405780a2240c00c890701a6240402b88ff0bae035202bc05724ba23d426688f281ab014406787a70d52185448140d380a2240c06787a70d52006448385d30c29014606688f70032241c48280cf0f3e3b4c069804300c2014497d8f9b1202173c17290db097e23e4133817e81a7034c064806081a723f406787a10eda034ca51890081a7012447e80cf0f421db491288fe819f006448387691209033646180cd09a223ca066c8c32072133c47a40518192143c3b4879f1da6014469040c98996230a028c4d7019219140289258819710d438a817c80a3134c3bf80cb0ed21e9c3cf86a91da6132c04e84c900a2235446188d1219e231411b8389170642c44a040cb89a64a7c1c490cf0139032626588ca8147082407f40a1840e0c0a04fc2e700c1026638a880910b1025e2d78dbb110a4534043408f88963ff201fc2d50271006e00d803e810f) (ReplayFast.packedGroup 6 0x642e294d30a6e018c92e833f013a03ae4ed8a510565039e07080190df200e420e408b81c200640168069000e1ea4394808b00722a12070c019005a19142ee81ff0ce5035e06b801481bb00640169129264e2e7206cc5730ae21a1c60440d78a6e010c44d81e681ab192c15180690ce61ea4394801914120c0a061c3fd204502ce06180b305d1034e00c8038819f3c6476f91e481773c247ef405580aa1c3408389c6815716ac1839106812f0be408193d2811b001c4e44085810a2dbc04b8b79041202ec39187270eda1c2416e86a90aa2093456e8619064a02349214097819e00649bb8b7d147a475c97e84d30b9e3cb456e84c9218a2d92042c085125e025c0fb80ab16f2010c00c80bb16ca1e245be4097810a025c88b809c812f445c04b8b13099a2b72042c08500862de405581851626133c4df40ab815607da067c1f7003231cc92480bb80322df47cf8a9a81570014102801918e62df4894807516ed02164df84cb16c9020616a85a91c99019e29a82f10b29004e75485171b9100261258008800f006400387690ce619240408677000e004c33986470ed219245be853d0c860a0c6d7802d098a271a003c6730c8e1da40338007153e021445b9071190243a421986430506045c81c83350dfa37bc01684c325b90216033903900ce001c54f87691f72020e898802c800f1da400c8083010a001c00740858106006403386770ed212640428d250116254a042c0070107006403384330cee19cc32386430ed222dc5d9808b09322efc4ad800521e207d408a40678cee19cc32387690032019c00c876901063ee43e040838ce6191c33b87691f7a2d1c13589ec80cf3eac003804b811622a4007c08b175d0036894899e8013168c29a855d00ce168c29a804b28120024742800f019e49742b2800d188e02ec1f991cd068603649838ef31d12519c3a086b7010602144468879197e122c67540838b46012c7428565001e02ec1f9806724ba47349838e8928ce1cf47828347066e14d4a04800d188e020c334884f0156225a05dc5350b46012ca04800d0709019e02585a300ce42da025c00f0b4614d433483610b1e31ec02594d3106642da025cfdb0b4615941b68c47001e163c00082a3045637ec1a18e8f1de60d9429a9499008617c415682451c9a39047ab919d197e1bcc3578cea801f033c2d185350cd2165490680bb043e003c66d80d2801f0d8429a85a30b2a4974a6990db0096003c2e1848281a70d8492e92851fb60db429a85a30b2a3bcc1c3834703f6003c427810101f209540b98036819f033c2d180d31d1d02ae15180ed0202041407c8d5b1b16341c0d48149024d019e2d185350106497433494d320a2012c033873f109e17bc13e922f0155034e2d1853528120024002800d043e3a14041925d0cd20a8c0098383070a534c19b83470e7e003c42785ef01da040408286c31ab6362c06b8e88819f168c00480cf0a6a001433483610b1e31ec747801329a620ca067c535000a168c92e86690b2a483405d800d019e3a3c009838729a6436c1a3873f0bde120a067c3691d1e414400940cb9f3e0182051c05901164422019c01905f100b60678bab005a197c16a823b006500b6016893f149e033c5d580331e4a4d2c5d18b61042e028c5cd804301962e42016ca4f019e2eac16c8b591746085c0009459243a0894911822718c6007401680b101823d1455580950515033ea6b82df01a6081433987a10e12033c06a8ba727fe2aaa067c0cf1752034c10282df0ce61e9c35487a10eda22745cd89ed22963b743fc861516520c942958ba70b9e42540f985c881ab034c10280cf17520b7c03a40d3800a2e6c16f89ed0ce62ca43d4872913aa01a49558cb9127d033e0218b9b0412010c5cd82df0ce61e843b691190ff22e8c0248ba681972fec555403384e6034c06580330d05032e00c82d5149e3cfc067403380323ff40198f3f174500ce2b280330b5e04e2019c01916c224fc52781250066032c6a340d380320b64768867f149e196c067cba30a122aaa065c14101821a7a05bc5b30ab20dfa05ac6510f6902a605484bd2a06203ca69889910be091c42340a9868602d408f81171e92222c21b80a8816b0d0c4908d48815320cc2b040a18872116a01bc0370032258c1758f9f0e461c643bf80a112a202a44ae82cd27da18c44a493f900862582054c0190aea02dc05a89251292130487f893c814302d44928575006e00644b182eb0412028426080a8816b15d401b801912c60bac46b80b512a2082405084c50153011c28081f7127a257411a853d015102d62ba80370032258c3f58fcd06920814106820b002e011c0378117016a257205bc963126a193c01b82eb17ee4c042698b8712e1022e03480b7013a006404585490506082495d89f10cd227845878daf197214ac25488d8816f1da43d487290f421db4322809d01163e7c9b38f2b29b2063c684898a811708242a4808b00d2132c04e92bb1972014433987690c5a12a40e5408b8996131404e80510ce6190c58782d680a31e843d4872900a20c22044c089011602dc05c8cd6816b022c07540ab8b923e242e6407fa2da194c2e54059994a266200dc93105c60162003c66b06ca01fc2d183d70a6a4974886801b066e0d1c041800700123c0c42792c505620ad415c80ab016a460c23e84291e86)))) (q (q (ReplayFast.packedGroup 6 0x35c003879f1da60144024805905ca139401a876712dd012600a80070f521ca40654021800a005400387a90e52006402880d72279001600b801900a2008485f8019001200fc04480150a6e00143d788e28043005c04e8003002e002400c8021009214dc00280af04160cfc0754021801209cc20a801901120054003879f1da60a0c001866f004202041cf80a11e2618ec2a285b300fe0f449b080a6802b020c00a800300ee012c002820500324c3c03a800326fa1c943ab808c80eb000c004807514c9020e00a80050012006406b85ad012d01de00a804b000a08140498077254e1ea439493271f3e283a03bc015000a081404980190086035c7b9404b802a0014102800300324c3c004804b14d225ec95380750f421ea453887090e52010c06b89ab01b9012e00a8005040a000c00c930f0012012c021809300ea2f3a025c019002a0014102800300120e8410580af29a64c3c02580770106024e10b8fa1254d020e00189f117663eac9464077905a2512025c003261e19bc16d944d0002085c5d9895b093249b200ac0190006014406a8a090f8e2962006c99b22023da2001c00d0006005402880d50fdd0056028800d00060064504800d00a2000c00a9003259d00560068017002a3ee402440158012199c006805100060d943ef85cf03d2005c00a804b00ee124c8f782fa80ef014497f8b3a8097006402540158012199c006805100060d943ef85cf003207a403b87a70f3e1aa4769801500a200647a58f4d09a652d43ce948900590126028841c80070a0c001404180a22bc2001c00d0006002429e866900a201046d7899a808301447b440038012005c00180490139000e00b80190012000c29e86690c82001c3cf8ed30f4e1aa40068051007e028c04185cf002a01046b640838a7a17247e887d5088a0404067404189a600fc20a800d003201440048003000e1e9c354801525fe2dc426d802d073e3c4c1e883411fde149a00ac6151789000e004853d1e4e02740048365002a14f4020800329da10543348641000e1ea4394830306120b940e4852709e611bc063812f01260af2020c0090a7a460c793800d00a22b3200ac53d0bf6087c938400d800a168c006829929310036020800981320024002829f21de0272004c0b7003200540418d6501320024639800504160bfc0068043021e030c58380bf1605030e04c8005040a005400387a10e121e9c35494510c31020e00680190105003604c804301c202dc00689a0816f038404c80430cde030c92e833f056610546328f8f1e1602dc1c040e18132001400a80990086039c070820b05fe238c09840e7815e0262070c43b0cd607d4273882708761c12069cbb925fe2b4a061c0050133014404c80c3002e413c57840c380a2005c7b440998032027402890bf00a2266c20a80c3099e026454440c3882a014404c8986815f083400240ad885e1ea2051c415073a357a050c6350cca008202cc0070f3e3b4c17d8f3b2496173c02c4091896a00b2034d20300590146028854901aa01a400387a90e521e9c37f87a10e121db41048f2b0606489418480e722ee153416e8249045a00f406880910a62094c35f821880a301a4028800681330bac79e90c10f61025615189ff1501022e23e806f86de149a031c2d309ca018ca7281c280c70d5c80e84e504364e9202cc215005901566db8304808b0e7c6ac85cb1dbe0112027c26d13cd01363448528807f005c04e401d9e7e021200bc099003a034c01f8069222a1be400c9039003a0cf4a81925d1f9a19b4105820d00c620b400b806f06463bc201fc44901a6445400e90390032140c2ec82db00b207846df40299ac2371c0a68c50803b4454014844920720074045803e803b007420a80192072140c22481e1005a00a4051804d1b7e131402a404d85362162014c33d2a0600a41378fcc80534974224833d207211540268fcc803b4454014801d067a013c785837e809f0cf41e6402988923ffc705401d8e2a007419e83cd073a11247058fff207218ec2e480c310b10076027833d08b610e41e694251c160e7405684492072007411e8241019d007631b801d03f202540578028809f0cf422a8e0b009e0cf41e69425073a02b422490390c6e20b40fc804f012a3d54014c0a1003200a2061c28701860e1a056c63f0f862172050c0ad014204f206ec96710562862040c0050bc643aa03bd0d52a4900e6021809c805b00e479f80e1005a107401680dd144e00b404084cf18222c82016c081005a18dc38a8e7301c2020401686370e2a01dc06e80811822285a03bc4d115c900b601c8f21003200b407080dd01da03c45248b9f0ca24ae403b937d04122e742e7870b0e4d03c606e80f118222932078c0190b2600b2076cb971726080452340dd9e6e00e2045c65f0641020601c80e1003200b44e5808b12da4ddc13989d10b2602044e6408b81c2272c01c8c111e7e273201cc08b13a600642688aed01ba00e440c40dd811603744e940e7841208ca070c08b01c202a440c40e18b5e445c99780e104d20272070d11719362b2426889a880cf196c03340dd89962e3a06bc5ad1c75022e07080dd29c6035c00387a90e52022c00c802d1f3e2a9a06bc06901ae035452340d781ae0376070808b01ce0014106820b01da497419f80dd284a296c4e140ed81c2039c002820b041a) (ReplayFast.packedGroup 6 0x2c42eb80c7014602845188021099a287c0438415004636ea063c09d014b010402185d7016209cc01088ed0012415452e8d511ce2053c6134071a7160292022c5cf0c4a1a14038903104be011408c86871c6902c605882ef0c9a475c9be8c11042e142439287130ef20a9c06c8467006602ac54c40b185de176c2eb91d70606304439287130ef2085c17782a70246134c13982a30c9a159434280d906a2119c06380db01622dfa06dc3a101023822063c47d018d035e0058a01092a280a01ac02103c201ec22b86370076010c00c80a3006a2302000c15f000103567d3800081a705b400040cf82d20002066c4bf09862bea008c011136d032e26c8a02818f2dd45b882011475030e13a93808063089411380311d01015e02b8210817f010c551401d803a02344db91d5135d025604a89ff144502ee01081e0817300744d740b787f602ce02183672022013e21b84548007013c00140ab8156000a02ec05d000502c69978002810f021c001406b80d6000a057d303000502b6796800281533fcc00140a79e4a000a052cf210005028e33d80028143197c00140998cba000a04bc5b10005024e2d780028123000c7f98f46811f0a74000408d803a26ca044c01d12d1003e072800e81070a640004059889e487c066805880e7010417c406380e644e403140378006001422a833500863cfc02e9453006d01fe03d803a806b32cc0dd803480fb3cfc001407b85360002010c00305b2000200ec09d0023000c0208019004228d400e800105b2249c79f81cd024a004403d91b7054d01ee00c8a008043000c00c8041003a193c010800105b2237c0e68a0100063cfc516830523aa1c845188ed30842001c34640218006008400082d91e7e01ec608891e80f7000c00e8f3f05de0734092917500fa1c9438982a7042e2a2a010c01d00060bbc010937d00020b64392891d1e7e1c4c0928d2d166d0086001801901563cfc97e91d70b9e1e1c26d90db00422ee2033c6e11dd1007604e84c5002a019c04e84c5002a010400180890039019e0208003144a02ac58b8019163616bc95c92fd04022c542e78067010900ce9a58002802b000c7fe865d002a007c0b1400180063cdc01980032582000403d4077842e23c48ea88ec80cb021451c8b6900ca2db2000c0031e6e000c00c80011ffa1a2a000c003003201dc2d88001140601fc0c28a01090e451a03fc00300ee16c400c800114063a7c0f0827303a236a203bc003003250143458001140601dc0018019280a1a2c0008a030016123c7474077830a28042438e8e8003000c341804100ee3cfc90e85af258201fc00c8abf1412000410b86c9244a1db43c687730e52257a040c041006501fe020801905f2000c72292c104e501de00180192582157c82d82f904e639141398019141208246f3405584e6012a028c00b14023a7c08482308093123c26a8dd6808f18843ed404581823ce2021c08f0005010679b8002807f148c0c480348077001422b403987da166a01bc005012100d6252850c805b12940c54021873e00b200fc4e70059005621d802c801f491405d400d817202ca004d117012d000e01a8039001a1344028808d001200540018c83007600dc02a82e10041003601a8015011a00e40018009001e320c01b803b001a0b8400f403b886a0a2417f4039801240e4001803f1f720232001c009006a023421a8f49006a00840018015012648946548772806b005c0044015807e023401d801509a20102010c03509a2007a004c03f0042000c02180090102497403b40218072011410480208073020401f821d0a92011c0048083073e35e401d8039082a40bc78983d1201e0d047c787710162036c549852519ae134c79a8c071c22024ca2c81f90a7a0ce2023c08101060e7c01f841b28fe0f4481087711525008601c8049099e011c0104049808e007a01cc03f010600ec01c84cf0029002600484cf009101de049803f002e020c01d8611067e319c0528389008a01fc8bd877f26b100fe01f8076809f0dec02740899622304451240759d4e11946b1404f8842038c341901706ee19ec31b845926960dc49bb80ab00320b64806813f03c20be40278d631a163a747538e971b92113c03a404f9412280c500868b0412121c700404b9caa36142558e56808b011402784d10095013e00b80888007000c0274097800602a201bc003006d024e00181f6811b000c27b408980062d2a041c003103102060018ad480ff000c494407780064b6203ac0032111018e001849e80bf000c25040598006128a02ac003144101460018ae08097000c5824049800627e2022c00313e901060018b0a8073000c5a94035800629fa010c0031521007e001898e802b000c4fe400f80062712006c00312f100260018b4e800f134c2904005886a00b2001c00900320034002801f0416534c0578a5b15ae002400694d3015e001400f820b14b6001c00180d2801b001c001866f0b66001400f8051001a0a74a4c4007800a0024003804100be00e2003c005003e010c028829f0019001600a80070f521ca400c800900a2005c002800f008608740108035005a43b40e484c100a900d620b839f009a0f42010cd79082e006416994af1b76431c833856900c63fb47a08044801f001400a80070032014406b802113d202b400740218012001400a80210032)) (q (ReplayFast.packedGroup 6 0x6e00580190082006c6088bfd12f5006e00c802100820122005c019006a133c4f8400581020014005850f00320084020801b0095003e00c8021008200e401d802b006d001600c804105f2012c020800b0a1e00640108005001e025c629400f809601f40209223001e002c287801900420a545938c0b005a145c28e895712b61ee4474400f8016143c00c80210082012c039817b000a00740078c0b0a2e14746288c4d28be455c054401d80420064005850f0082012c039801b800a30ba005c019008201f400d80330016004c00e8073140630bc00c802100e6010413a829500a5007600c804105f201f4005801300820064501802103c20aea009c0190042013a005c01b0016008c02b801d1b760094a5e8012804b010400c807d057e023c0f28c6317f200a40214013806200640108041009601cc09d9001007e004c0218a09012a0ca4606815517d1007600d800b0046015c013802f004a06dc00e402580fa01445fc401d806200cc020804b005e026400c802100fa3f4c09d9001007e16640288c49004a113c00e4027806200bc04c80190042010491f841509e61b840268bf502764004013859928e601146174051806200640208abf141208240284057806609ca029d001002500a600c8041099a0252011c03304e6012c09180530052008c04180788047012c02b80310042023c05480190082282410480228053008401440538246014a02bc1230032010417c805c805f008402080d48017006c22f804b00be1d6436c800a805b0064010804100ee30840618c1c803f0064010804112b60bbc474400b804200cc04c8019008201f417c800b003e2fe47e98c2100ee255c4ad800791d24d148eb8401000d007e00c80210082002c17c80a908be012c0918c6b1806007c045908f005d007e279802d003d006e00c80210082012c03e801700aa004417c801b0016016c02b945f00f62fe45f380ef08ca0164625836b1891006e00c804105f2012c00d812300ba010c245868a80bb01ec0a5401b8032010417c804b0042006c245868b17f201ec65b80128037006402082f90042006c0218bf880b7006402082f900960154008802100fa002c628805708c611845fc8c4b196e01ba02bc01900e9015603e809708420244290404f9286013c4a54051a4424462027c04100562392025c04b04e6013c04188ea809f010403e9223186d012e04b8c5a809330444784047805623b2002c00501ad0076002801c808b00140284043800a280201fc0051fc500f600280b88077001448f4039800a249a01bc00511bd00d60028b46806302ac04980108057003410b82ef24d20aa43db86310f31004e00982ed19ce055c6054013989e2b9c6e2401184e6006402082f9004200440058e588023004c00881090082006413980811d3e3962014c07d00821b8411340118082006400b807d000a02240468011040202e200dc041013d005e002809c8027010413980a91a0239c40008d51029e05446d98f8b187500265ea93a2800b006402080090a1e02ec02180090a1e00c400b80090a1e0be400d8dc30026025c03680470056001421b94070072012a00dc01b0012010c34584d500fd006e00482f9008600dc01d8001003600fc17c8009008600dc01d800100361a2c24781d51bad006e6e18035003600a201bc00905f2010c01b814520aa00f46e1801b057500f6021803700121a2c0ea8048806f002417c803f006b143c02184471b863a946e3801b18a20344009837508ba3a54000803d00b6018a00dc37b06ee4e2c051401380263a9a004c009140600d42948043006e028c0358637000211541bb801b007f008400540378012010c345807d140600d487685290a46013c1ba806d06f611740028027007e030413a805c806b002450180430d1601f405f803508aa117403886370c7e033c051823f011e0adc370806706de0312017cc5117f2334c5f34009808600bc004807d002e021402280550a5201845b18a3916da2b6c05880b502f2130c002806900ae378c01b8ade80ab01f4021803508ba01c4067808700c90116021802f00fa005c17c804506ea025c1bd806d08ba019400284370002108c01c80a1028a0aec13c851f00a9028603e802f008a010c04b8075810a008449991d5126d0116051863700f6115a017c2f9008600bc022805b0002117422b8375015d016e00b804300ea0dbc04b916700b501d6051863708aa0da403a8e9c808b0be40228523009e02841ba804300d63a74000807481430be40228523009e010c22e8455000218dc00280a3007e03047d8807d06f60176113808f0179013e0218369009e0172022c07d0a3e02fc02d83ef016500be017807d008a148405b808701a600d41bf408780fa148405b8035151a037c1bf4045805e0be405f803500fa010c22a80051cbe0bcc059805a806f029c05b8021012e4e32017c529008600bc018c2f300fd00be010804300fa415417c805b006e00c401784db098a516c714402f802e0332006c5d70162003402080970126297402080b10bae003404b802111da309c0588041001a025c2b281cd005d008e60b8fff06f60de41b98c9d1be237ac8698dec801b010401185cf0066176c058800d0c46189494d80e9008900362b280870066514c00685c70a860d9a043c565015a28743118413016613345174023814a) (q (ReplayFast.packedGroup 3 0x30c02e400180160014000800900aa004c263800e8013008402080090046011a004c03100420104342894f1ff24752000c0050016006c0048055003200cc04b802100821a140068073000232dca2f802502a6372400e8dda804b01043428d0b1a3a0076065868a801b00140048097001a08ac00e8567011e24e200ec0050012015405d400d8066025c0068d4302a238ca006c0210082000465b8cf902a63692004c01d00460824020801d001a1a14004809a80471934006911d0f1a1e3c3b6877904e2446200ec03100821a1452e8a0923a9006e015800a8033025c02094a68017002c00d80310032010453085091575) (ReplayFast.packedGroup 2 0x5c003800100060012003c001002e00840648010800b008469e800180fa002c000801700aa00f400280070042255a003c0410042007c003400580020014042801709820052002c041085a122c0008005099e25ca002c00508be005c02a807b00820514005868505de11a4a068cb7039e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33055 : (runProg 6 (evenMask 217) (s33055,get4 s33055 0) p33055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h46 h52 h54 h64 h84 h90 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s33055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4088 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5421 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,(R Z6762 u52 52),Z2030,Z2030⟩,⟨Z2868,(R (R Z7562 u52 52) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4594,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5541 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2239 u108 108),(R Z6906 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7743 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4822 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),Z5745,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32)⟩,⟨Z2446,(R (R Z7126 u24 24) u52 52),Z2446,Z2446⟩,Z3515⟩,⟨⟨Z621,(R (R Z4970 u78 78) u93 93),Z621,Z621⟩,⟨(R u100 Z1867 100),Z5814,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2647,(R Z7310 u28 28),Z2647,Z2647⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5462,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2073 100),Z6809,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2923,(R Z7594 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z305 7),Z4654,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5557 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2267 u36 36),(R Z6961 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3326,Z7788,Z3326,Z3326⟩⟩,⟨⟨(R Z488 u78 78),Z4864,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1703 65),Z5763,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7188,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3614⟩,⟨⟨(R u7 Z707 7),(R Z5009 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1909,Z5830,Z1909,Z1909⟩,⟨Z2694,Z7418,Z2694,Z2694⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4398 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5479,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7650 u28 28) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4736 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,(R Z5582 u93 93),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7007 u52 52),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3380,(R Z7843 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z544,Z4883,Z544,Z544⟩,⟨(R u100 Z1751 100),Z5779,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2548 121),Z7224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨(R u71 Z746 71),(R Z5025 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u46 Z1939 46),Z5858,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2758,(R (R Z7451 u28 28) u52 52),Z2758,Z2758⟩,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4552,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z5498,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6886,Z2194,Z2194⟩,⟨(R u121 Z3055 121),(R (R Z7714 u24 24) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4804,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5723,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2423,(R Z7066 u52 52),Z2423,Z2423⟩,Z3428⟩,⟨⟨Z577,Z4901,Z577,Z577⟩,⟨(R u100 Z1794 100),Z5795,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7262,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3750⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5041 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1990 7),Z6733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,(R Z7491 u28 28),Z2848,Z2848⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4103 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5425 u93 93),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R Z2055 u36 36),(R Z6783 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2874,(R Z7579 u24 24),Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4612,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5545 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z6922 u28 28),Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7757 u28 28) u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z453,Z4851,Z453,Z453⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z5751,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2451,(R Z7141 u108 108),Z2451,Z2451⟩,Z3528⟩,⟨⟨(R Z647 u78 78),(R (R Z4974 u78 78) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨Z2655,(R Z7353 u28 28),Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4346,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5466,Z969,Z969⟩,⟨Z2080,(R Z6818 u24 24),Z2080,Z2080⟩,⟨(R (R Z2928 u118 118) u128 128),Z7602,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4668,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R Z5564 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2304 46),Z6976,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3335,(R Z7794 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z515,Z4868,Z515,Z515⟩,⟨Z1729,Z5767,Z1729,Z1729⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7193,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3619⟩,⟨⟨(R u7 Z716 7),(R Z5013 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1920,Z5836,Z1920,Z1920⟩,⟨(R u100 Z2700 100),(R (R Z7434 u24 24) u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4414 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),Z5483,(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54)⟩,⟨(R u46 Z2141 46),Z6848,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3021 57),(R (R Z7691 u24 24) u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4742 u78 78),Z334,Z334⟩,⟨Z1389,Z5709,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7036 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3386,(R Z7852 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z548,Z4887,Z548,Z548⟩,⟨Z1755,Z5783,Z1755,Z1755⟩,⟨Z2560,(R Z7239 u24 24),Z2560,Z2560⟩,Z3670⟩,⟨⟨Z758,(R Z5029 u78 78),Z758,Z758⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7459 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z5502,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R Z6890 u24 24),Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R (R Z7721 u24 24) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4808,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1555 32),Z5728,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2429,Z7077,Z2429,Z2429⟩,Z3445⟩,⟨⟨Z584,(R Z4956 u78 78),Z584,Z584⟩,⟨(R u100 Z1845 100),Z5799,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2630,Z7284,Z2630,Z2630⟩,Z3763⟩,⟨⟨Z811,(R Z5046 u78 78),Z811,Z811⟩,⟨(R u7 Z1996 7),Z6740,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,(R Z7513 u24 24),Z2854,Z2854⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4118 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5429 u93 93),Z917,Z917⟩,⟨(R u100 Z2061 100),(R Z6789 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2878,(R (R Z7586 u24 24) u52 52),Z2878,Z2878⟩⟩,⟨⟨Z269,Z4619,Z269,Z269⟩,⟨(R u90 Z1317 90),(R Z5549 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2252,(R Z6930 u52 52),Z2252,Z2252⟩,⟨Z3257,(R (R Z7766 u28 28) u52 52),Z3257,Z3257⟩⟩,⟨⟨(R Z466 u26 26),Z4855,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u1 Z1675 1),Z5755,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u46 Z2455 46),Z7158,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3574⟩,⟨⟨Z653,(R (R Z4978 u78 78) u93 93),Z653,Z653⟩,⟨Z1894,Z5822,Z1894,Z1894⟩,⟨Z2659,(R Z7400 u24 24),Z2659,Z2659⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5470,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z6832 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),(R Z7627 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4698,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R Z5569 u93 93),Z1369,Z1369⟩,⟨Z2336,(R (R Z6988 u24 24) u108 108),Z2336,Z2336⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩,⟨⟨Z522,Z4872,Z522,Z522⟩,⟨(R Z1736 u36 36),Z5771,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2516 57),(R Z7200 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3635⟩,⟨⟨(R u7 Z723 7),(R Z5017 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨(R u100 Z2709 100),(R Z7441 u24 24),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4516,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z5488,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2154 46),Z6853,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3031 57),(R Z7697 u24 24),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4746 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z5713,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7044,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3413⟩,⟨⟨Z555,Z4892,Z555,Z555⟩,⟨Z1765,Z5787,Z1765,Z1765⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7246 u24 24) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3692⟩,⟨⟨(R u32 Z774 32),(R Z5033 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5868,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2826,Z7469,Z2826,Z2826⟩,Z4010⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4571,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5507,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2230,Z6894,Z2230,Z2230⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z7728 u24 24) u52 52) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4812,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,Z5732,Z1566,Z1566⟩,⟨Z2433,(R Z7084 u24 24),Z2433,Z2433⟩,Z3472⟩,⟨⟨(R Z595 u108 108),(R Z4960 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u100 Z1851 100),Z5804,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2637 u52 52),(R Z7290 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5050 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),Z6750,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2858,(R Z7517 u24 24),Z2858,Z2858⟩,(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5457,Z943,Z943⟩,⟨(R u100 Z2069 100),(R Z6802 u108 108),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z7590 u28 28),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4644,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5553 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2261,Z6939,Z2261,Z2261⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7778 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z480 90),Z4860,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z7166,Z2463,Z2463⟩,Z3591⟩,⟨⟨Z663,(R Z5005 u78 78),Z663,Z663⟩,⟨Z1900,Z5826,Z1900,Z1900⟩,⟨Z2663,(R Z7409 u52 52),Z2663,Z2663⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4386 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5474,Z1049,Z1049⟩,⟨(R u121 Z2119 121),(R Z6836 u24 24),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),(R Z7634 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4716,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5575 u93 93),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6995 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3372,(R Z7832 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z535,Z4876,Z535,Z535⟩,⟨Z1743,Z5775,Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z7216 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R u71 Z739 71),(R Z5021 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1931,Z5851,Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4535,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6878 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3045 121),(R (R Z7703 u24 24) u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4750 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1436 90),Z5717,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2407,(R Z7058 u28 28),Z2407,Z2407⟩,Z3422⟩,⟨⟨Z564,Z4896,Z564,Z564⟩,⟨(R Z1789 u36 36),Z5791,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2602,(R Z7254 u28 28),Z2602,Z2602⟩,Z3725⟩,⟨⟨Z791,(R Z5037 u78 78),Z791,Z791⟩,⟨(R u7 Z1981 7),Z6713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,(R (R Z7484 u52 52) u108 108),Z2834,Z2834⟩,Z4022⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4584,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5534 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2235,Z6898,Z2235,Z2235⟩,⟨Z3106,(R Z7734 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5736,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2439,(R Z7105 u52 52),Z2439,Z2439⟩,Z3505⟩,⟨⟨Z599,(R Z4964 u78 78),Z599,Z599⟩,⟨(R u100 Z1860 100),Z5808,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2643,Z7298,Z2643,Z2643⟩,Z3787⟩,⟨⟨(R u65 Z849 65),(R Z5054 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,(R (R Z7527 u28 28) u108 108),Z2863,Z2863⟩,(R (R Z4068 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5422 u93 93),Z859,Z859⟩,⟨Z2044,Z6770,Z2044,Z2044⟩,⟨Z2869,(R Z7568 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4595,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5542 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2240 u108 108),Z6918,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7751 u28 28),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4823 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),Z5746,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2448,(R Z7128 u28 28),Z2448,Z2448⟩,Z3519⟩,⟨⟨Z625,(R (R Z4971 u78 78) u93 93),Z625,Z625⟩,⟨(R (R u100 Z1868 100) u108 108),Z5815,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2649,(R Z7322 u28 28),Z2649,Z2649⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4340,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z5463,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2074 100),Z6813,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7595 u28 28) u52 52),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4658,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5558 u93 93),Z1341,Z1341⟩,⟨(R Z2268 u36 36),Z6965,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3327,(R Z7789 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z493,Z4865,Z493,Z493⟩,⟨(R u65 Z1704 65),Z5764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7189,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3615⟩,⟨⟨(R u7 Z710 7),(R Z5010 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1911,Z5831,Z1911,Z1911⟩,⟨(R u100 Z2695 100),(R Z7419 u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4402 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5480,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R Z7671 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4737 u78 78) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,(R Z5584 u93 93),Z1385,Z1385⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7017,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3382,(R (R Z7844 u52 52) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z545,Z4884,Z545,Z545⟩,⟨(R u100 Z1752 100),Z5780,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2550 121),(R Z7225 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3661⟩,⟨⟨(R u71 Z748 71),(R Z5026 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u46 Z1942 46),Z5859,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2761,Z7456,Z2761,Z2761⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5499,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6887,Z2196,Z2196⟩,⟨(R u121 Z3056 121),(R Z7715 u24 24),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4805,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5725,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2426,Z7068,Z2426,Z2426⟩,Z3430⟩,⟨⟨Z578,Z4903,Z578,Z578⟩,⟨(R u100 Z1796 100),Z5796,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7263 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3754⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5043 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1992 7),(R Z6737 u24 24),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,Z7492,Z2851,Z2851⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4112 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R Z5426 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z2057 100),Z6784,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2875,(R Z7581 u24 24),Z2875,Z2875⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4614,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5546 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6923,Z2246,Z2246⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7761 u28 28) u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),Z4852,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1663 1),Z5752,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2452,(R Z7143 u52 52),Z2452,Z2452⟩,Z3531⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4975 u78 78) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1873,Z5819,Z1873,Z1873⟩,⟨Z2656,(R (R Z7360 u28 28) u52 52),Z2656,Z2656⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),Z5467,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2083,(R Z6825 u108 108),Z2083,Z2083⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7603 u52 52),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4670,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R Z5565 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R (R Z6982 u24 24) u28 28),Z2310,Z2310⟩,⟨Z3339,Z7809,Z3339,Z3339⟩⟩,⟨⟨Z517,Z4869,Z517,Z517⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,⟨Z2507,Z7197,Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R Z5014 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1921,Z5837,Z1921,Z1921⟩,⟨Z2703,(R Z7437 u24 24),Z2703,Z2703⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4416 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),Z5484,(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,⟨(R u46 Z2147 46),Z6849,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3022 57),(R (R (R Z7693 u24 24) u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4743 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,Z5710,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7038,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3388⟩,⟨⟨Z550,Z4888,Z550,Z550⟩,⟨Z1756,Z5784,Z1756,Z1756⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7243 u24 24),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u32 Z764 32),(R Z5030 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1963,Z5865,Z1963,Z1963⟩,⟨(R (R Z2769 u118 118) u125 125),Z7463,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z5504,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2215,(R Z6891 u28 28),Z2215,Z2215⟩,⟨(R u121 Z3060 121),(R (R Z7723 u24 24) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z386,Z4809,Z386,Z386⟩,⟨(R u32 Z1557 32),Z5729,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2430,(R Z7078 u108 108),Z2430,Z2430⟩,Z3446⟩,⟨⟨Z586,(R Z4957 u78 78),Z586,Z586⟩,⟨(R u100 Z1847 100),Z5800,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2632,(R Z7285 u52 52),Z2632,Z2632⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R Z5047 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),(R Z6744 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,(R Z7514 u24 24),Z2855,Z2855⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4120 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z922 20),Z5454,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z2062 100),Z6790,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7587 u24 24),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z286,Z4624,Z286,Z286⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5550 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2254,Z6932,Z2254,Z2254⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7768 u28 28) u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z469 90),Z4857,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u65 Z1689 65),Z5756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2456 46),(R Z7163 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3575⟩,⟨⟨Z654,(R Z5002 u78 78),Z654,Z654⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨Z2660,(R Z7401 u28 28),Z2660,Z2660⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z5471,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u121 Z2112 121),(R Z6833 u24 24),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7628 u52 52) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z5570 u93 93),Z1370,Z1370⟩,⟨Z2339,(R (R Z6990 u24 24) u52 52),Z2339,Z2339⟩,⟨Z3353,(R Z7825 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z523,Z4873,Z523,Z523⟩,⟨(R u100 Z1739 100),Z5772,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2518 57),(R Z7204 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3637⟩,⟨⟨(R u7 Z725 7),(R Z5018 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,Z5846,Z1925,Z1925⟩,⟨(R Z2714 u84 84),(R (R Z7442 u24 24) u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z5489,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6854 u52 52),Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z7698 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4747 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1423 90),Z5714,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2401,(R Z7049 u108 108),Z2401,Z2401⟩,Z3415⟩,⟨⟨Z557,Z4893,Z557,Z557⟩,⟨Z1782,Z5788,Z1782,Z1782⟩,⟨Z2589,(R Z7247 u24 24),Z2589,Z2589⟩,Z3696⟩,⟨⟨(R u32 Z775 32),(R Z5034 u78 78),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5869,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2827,(R Z7472 u52 52),Z2827,Z2827⟩,Z4014⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4578,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5508,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2232,Z6895,Z2232,Z2232⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7729 u24 24) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4815 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1597,Z5733,Z1597,Z1597⟩,⟨Z2434,(R Z7093 u52 52),Z2434,Z2434⟩,Z3498⟩,⟨⟨(R Z596 u108 108),(R Z4961 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u100 Z1854 100),Z5805,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2638 u52 52),(R Z7292 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R Z5051 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2859,(R (R Z7518 u24 24) u108 108),Z2859,Z2859⟩,(R Z4063 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z5458,Z954,Z954⟩,⟨Z2070,(R Z6804 u52 52),Z2070,Z2070⟩,⟨Z2910,(R Z7591 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4646,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5554 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2263 u36 36),(R Z6942 u108 108),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3263 u125 125),Z7779,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z481,Z4861,Z481,Z481⟩,⟨(R u65 Z1698 65),Z5760,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2469 46),(R (R Z7168 u52 52) u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3594⟩,⟨⟨(R u46 Z667 46),(R Z5006 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1902,Z5827,Z1902,Z1902⟩,⟨Z2664,(R Z7412 u24 24),Z2664,Z2664⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4392 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,Z5475,Z1062,Z1062⟩,⟨(R u121 Z2121 121),(R (R Z6837 u24 24) u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),(R (R Z7639 u24 24) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4726,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,(R Z5576 u93 93),Z1376,Z1376⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3373,(R Z7835 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z540,Z4879,Z540,Z540⟩,⟨Z1746,Z5776,Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z7217 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨(R u71 Z740 71),(R Z5022 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u46 Z1933 46),Z5852,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7447 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨(R u7 Z1149 7),Z5495,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6879 u52 52) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7704 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4799 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5718,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2413,Z7059,Z2413,Z2413⟩,Z3424⟩,⟨⟨Z573,Z4897,Z573,Z573⟩,⟨(R Z1790 u36 36),Z5792,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7255 u28 28) u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3727⟩,⟨⟨Z802,(R Z5038 u78 78),Z802,Z802⟩,⟨(R u7 Z1984 7),(R Z6720 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,(R Z7486 u52 52),Z2836,Z2836⟩,Z4024⟩⟩,⟨⟨⟨Z194,Z4586,Z194,Z194⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5535 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2236 u108 108),(R Z6899 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z7737 u28 28) u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4819 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5737,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2440,(R Z7107 u24 24),Z2440,Z2440⟩,Z3508⟩,⟨⟨Z603,(R Z4965 u78 78),Z603,Z603⟩,⟨(R u100 Z1863 100),Z5809,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2644,Z7300,Z2644,Z2644⟩,Z3789⟩,⟨⟨(R u65 Z851 65),(R Z5055 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z6759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,(R (R Z7529 u28 28) u52 52),Z2864,Z2864⟩,(R Z4080 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4096 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5423 u93 93),Z864,Z864⟩,⟨(R Z2052 u36 36),Z6780,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2872,(R Z7574 u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4596,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5543 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,⟨Z3211,(R (R Z7752 u28 28) u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),(R Z4824 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5748,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨Z2449,(R (R Z7133 u28 28) u108 108),Z2449,Z2449⟩,Z3522⟩,⟨⟨Z638,(R (R Z4972 u78 78) u93 93),Z638,Z638⟩,⟨(R (R u100 Z1869 100) u108 108),Z5816,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2651,(R Z7344 u24 24),Z2651,Z2651⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z5464,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2075 100),(R Z6814 u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7596 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4662,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5559 u93 93),Z1358,Z1358⟩,⟨Z2295,(R Z6967 u108 108),Z2295,Z2295⟩,⟨Z3328,(R Z7791 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z503,Z4866,Z503,Z503⟩,⟨Z1712,Z5765,Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7191 u24 24),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3616⟩,⟨⟨(R u7 Z713 7),(R Z5011 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1914,Z5833,Z1914,Z1914⟩,⟨Z2697,(R Z7421 u52 52),Z2697,Z2697⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4406 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),Z5481,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2131,(R Z6845 u28 28),Z2131,Z2131⟩,⟨(R u57 Z3019 57),(R (R Z7688 u24 24) u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4740 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,(R Z5585 u93 93),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7020 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3384,(R Z7848 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z546,Z4885,Z546,Z546⟩,⟨(R u100 Z1753 100),Z5781,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2551 121),(R Z7227 u24 24),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),(R Z5027 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1951,Z5861,Z1951,Z1951⟩,⟨Z2764,(R Z7457 u108 108),Z2764,Z2764⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4556,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z5500,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6888,Z2198,Z2198⟩,⟨(R u121 Z3057 121),(R (R Z7716 u24 24) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4806,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z5726,Z1553,Z1553⟩,⟨Z2427,(R Z7072 u28 28),Z2427,Z2427⟩,Z3441⟩,⟨⟨Z580,(R (R Z4952 u78 78) u93 93),Z580,Z580⟩,⟨(R u100 Z1799 100),Z5797,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2613,(R Z7276 u52 52),Z2613,Z2613⟩,Z3756⟩,⟨⟨(R Z809 u96 96),(R Z5044 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1993 7),(R Z6738 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z7497 u108 108),Z2852,Z2852⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4114 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),(R Z5427 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2058,Z6785,Z2058,Z2058⟩,⟨Z2876,(R Z7582 u24 24),Z2876,Z2876⟩⟩,⟨⟨Z247,Z4616,Z247,Z247⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5547 u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2248,Z6925,Z2248,Z2248⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7763 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z462,Z4853,Z462,Z462⟩,⟨(R u1 Z1666 1),Z5753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2453,Z7144,Z2453,Z2453⟩,Z3534⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4976 u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1879,Z5820,Z1879,Z1879⟩,⟨Z2657,(R Z7381 u52 52),Z2657,Z2657⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z5468,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R (R Z6829 u24 24) u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),(R Z7621 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4686,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),(R Z5566 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2332,(R Z6983 u24 24),Z2332,Z2332⟩,⟨Z3341,(R Z7812 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z518,Z4870,Z518,Z518⟩,⟨(R Z1733 u36 36),Z5769,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2509 57),(R Z7198 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R u7 Z720 7),(R Z5015 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1922,Z5841,Z1922,Z1922⟩,⟨(R u100 Z2704 100),(R Z7438 u24 24),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4420 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),Z5485,(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,⟨(R u46 Z2149 46),Z6851,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3029 57),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4744 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,Z5711,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7040,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3390⟩,⟨⟨Z551,Z4889,Z551,Z551⟩,⟨Z1758,Z5785,Z1758,Z1758⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7244 u24 24) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R u32 Z770 32),(R Z5031 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5866,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7464 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4006⟩⟩,⟨⟨⟨Z141,Z4564,Z141,Z141⟩,⟨(R u71 Z1174 71),Z5505,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2226,Z6892,Z2226,Z2226⟩,⟨Z3069,(R (R Z7725 u24 24) u52 52),Z3069,Z3069⟩⟩,⟨⟨Z387,Z4810,Z387,Z387⟩,⟨(R u32 Z1558 32),Z5730,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2431,Z7079,Z2431,Z2431⟩,Z3470⟩,⟨⟨Z589,(R Z4958 u78 78),Z589,Z589⟩,⟨(R u100 Z1848 100),Z5801,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2634 u52 52),(R Z7287 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z5048 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2007 71),(R Z6746 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2856,(R Z7515 u24 24),Z2856,Z2856⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4314 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z924 20),Z5455,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z2067 100),(R Z6791 u52 52),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z7588 u28 28),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4631,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5551 u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2255,(R Z6936 u28 28),Z2255,Z2255⟩,⟨(R (R Z3259 u125 125) u128 128),Z7773,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z470,Z4858,Z470,Z470⟩,⟨(R u65 Z1692 65),Z5757,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z7164,Z2459,Z2459⟩,Z3579⟩,⟨⟨(R u46 Z656 46),(R Z5003 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1898,Z5824,Z1898,Z1898⟩,⟨Z2661,(R Z7407 u108 108),Z2661,Z2661⟩,Z3833⟩⟩,⟨⟨⟨Z35,Z4368,Z35,Z35⟩,⟨Z1023,Z5472,Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z6834 u24 24),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),(R Z7630 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4704,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5571 u93 93),Z1372,Z1372⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,(R (R Z7828 u52 52) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z525,Z4874,Z525,Z525⟩,⟨(R u100 Z1740 100),Z5773,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2535 121),(R Z7211 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3641⟩,⟨⟨(R u71 Z733 71),(R Z5019 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,Z5848,Z1928,Z1928⟩,⟨Z2719,(R Z7443 u24 24),Z2719,Z2719⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4526,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5492,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6874 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3033 57),(R Z7699 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4748 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1424 90),Z5715,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2402,(R Z7051 u52 52),Z2402,Z2402⟩,Z3417⟩,⟨⟨Z559,Z4894,Z559,Z559⟩,⟨(R Z1787 u36 36),Z5789,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2590,(R Z7248 u28 28),Z2590,Z2590⟩,Z3716⟩,⟨⟨(R u32 Z777 32),(R Z5035 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5871,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2828,(R Z7479 u108 108),Z2828,Z2828⟩,Z4018⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4580,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5532 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2233,Z6896,Z2233,Z2233⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7732 u24 24) u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4816 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,Z5734,Z1598,Z1598⟩,⟨Z2435,(R Z7096 u24 24),Z2435,Z2435⟩,Z3501⟩,⟨⟨(R Z597 u108 108),(R Z4962 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u100 Z1856 100),Z5806,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2640,Z7293,Z2640,Z2640⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R Z5052 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R Z6753 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2860,(R (R Z7520 u24 24) u52 52),Z2860,Z2860⟩,(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5460,Z958,Z958⟩,⟨Z2071,(R Z6807 u24 24),Z2071,Z2071⟩,⟨Z2911,(R Z7592 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z302 7),Z4648,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u90 Z1328 90),(R Z5555 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2264 u36 36),(R Z6948 u24 24),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3319,(R Z7780 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z482 90),Z4862,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1700 65),Z5761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z7170 u52 52),Z2472,Z2472⟩,Z3596⟩,⟨⟨(R u46 Z670 46),(R Z5007 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1903,Z5828,Z1903,Z1903⟩,⟨Z2665,(R Z7413 u28 28),Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4394 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5476,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),(R Z6838 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R (R Z7641 u24 24) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4730,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1377,(R Z5579 u93 93),Z1377,Z1377⟩,⟨(R Z2347 u125 125),(R (R Z6997 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,(R (R Z7838 u52 52) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z541,Z4881,Z541,Z541⟩,⟨(R u100 Z1749 100),Z5777,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2544 121),Z7218,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩,⟨⟨(R u71 Z742 71),(R Z5023 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u46 Z1935 46),Z5855,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7449 u28 28) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4546,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6884,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3047 121),(R Z7707 u24 24),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4802,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,Z5720,Z1461,Z1461⟩,⟨Z2420,Z7061,Z2420,Z2420⟩,Z3425⟩,⟨⟨Z574,Z4899,Z574,Z574⟩,⟨Z1791,Z5793,Z1791,Z1791⟩,⟨(R (R Z2608 u118 118) u122 122),Z7258,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3729⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5039 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1986 7),(R Z6727 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,(R Z7488 u52 52),Z2837,Z2837⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4590,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5536 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u108 108),Z6900,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z7739 u28 28) u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4820 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5741,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2441,(R Z7119 u24 24),Z2441,Z2441⟩,Z3509⟩,⟨⟨Z609,(R (R Z4968 u78 78) u93 93),Z609,Z609⟩,⟨(R (R u100 Z1865 100) u108 108),Z5810,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2645,(R Z7303 u108 108),Z2645,Z2645⟩,Z3801⟩,⟨⟨(R u65 Z853 65),(R Z5056 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),(R Z6760 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2865,(R Z7555 u52 52),Z2865,Z2865⟩,(R Z4082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4102 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z5424 u93 93),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R Z2053 u36 36),(R Z6782 u24 24),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2873,(R (R Z7578 u24 24) u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4602,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5544 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,(R Z6921 u24 24),Z2243,Z2243⟩,⟨Z3231,(R Z7754 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z436,(R Z4825 u93 93),Z436,Z436⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),Z5749,(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨Z2450,(R (R Z7135 u28 28) u52 52),Z2450,Z2450⟩,Z3524⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4973 u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5817,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2652,(R (R Z7351 u24 24) u52 52),Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4344,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z5465,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,Z6815,Z2076,Z2076⟩,⟨(R Z2927 u118 118),Z7598,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z4666,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1362 u28 28),(R Z5560 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2297 46),(R Z6972 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3333,(R (R Z7792 u52 52) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z514,Z4867,Z514,Z514⟩,⟨Z1720,Z5766,Z1720,Z1720⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7192 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3617⟩,⟨⟨(R u7 Z714 7),(R Z5012 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1919,Z5834,Z1919,Z1919⟩,⟨(R u100 Z2698 100),(R Z7423 u24 24),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4408 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1082 22),Z5482,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2136,(R (R Z6846 u28 28) u52 52),Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R (R Z7690 u24 24) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4741 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,(R Z5586 u93 93),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7027 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3385,(R (R Z7849 u52 52) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z547,Z4886,Z547,Z547⟩,⟨(R u100 Z1754 100),Z5782,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2556,(R (R Z7238 u24 24) u28 28),Z2556,Z2556⟩,Z3665⟩,⟨⟨(R u71 Z751 71),(R Z5028 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨(R (R Z2766 u118 118) u125 125),Z7458,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4560,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z5501,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6889,Z2207,Z2207⟩,⟨(R u121 Z3058 121),(R Z7717 u24 24),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4807,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1554 32),Z5727,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2428,Z7073,Z2428,Z2428⟩,Z3443⟩,⟨⟨Z583,(R Z4955 u78 78),Z583,Z583⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,⟨Z2629,(R Z7281 u52 52),Z2629,Z2629⟩,Z3757⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5045 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1995 7),Z6739,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2853,(R (R Z7512 u24 24) u28 28),Z2853,Z2853⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4116 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5428 u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2059,Z6788,Z2059,Z2059⟩,⟨Z2877,(R (R Z7584 u24 24) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u22 Z267 22),Z4618,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 Z1316 90),(R Z5548 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2249,(R Z6928 u108 108),Z2249,Z2249⟩,⟨Z3254,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R Z464 u26 26),Z4854,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z7156 u52 52),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R Z651 u93 93),(R (R Z4977 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,⟨Z2658,(R (R Z7393 u52 52) u108 108),Z2658,Z2658⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),Z5469,(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨(R u57 Z2089 57),(R Z6830 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z7625 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4696,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R Z5567 u93 93),Z1368,Z1368⟩,⟨Z2334,(R Z6984 u24 24),Z2334,Z2334⟩,⟨Z3351,(R Z7821 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z519,Z4871,Z519,Z519⟩,⟨(R Z1734 u36 36),Z5770,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z7199,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R Z5016 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1923,Z5842,Z1923,Z1923⟩,⟨(R u100 Z2706 100),(R (R Z7440 u24 24) u108 108),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5487,Z1129,Z1129⟩,⟨Z2151,(R Z6852 u108 108),Z2151,Z2151⟩,⟨(R u57 Z3030 57),(R (R Z7696 u24 24) u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4745 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7043 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3412⟩,⟨⟨Z553,Z4891,Z553,Z553⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7245 u24 24),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u32 Z772 32),(R Z5032 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1973 u118 118),Z5867,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2825,Z7465,Z2825,Z2825⟩,Z4008⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4570,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u71 Z1175 71),Z5506,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2228,Z6893,Z2228,Z2228⟩,⟨Z3071,(R (R Z7727 u24 24) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),Z4811,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1560 32),Z5731,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2432,(R Z7080 u52 52),Z2432,Z2432⟩,Z3471⟩,⟨⟨(R Z594 u108 108),(R Z4959 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u100 Z1850 100),Z5802,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2635 u52 52),(R (R Z7288 u52 52) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),(R Z5049 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z6749,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2857,(R Z7516 u24 24),Z2857,Z2857⟩,(R Z4061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4316 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),Z5456,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z2068 100),(R Z6795 u24 24),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z7589 u28 28),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4642,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1322 90),(R Z5552 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2258,Z6937,Z2258,Z2258⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7774 u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),Z4859,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1694 65),Z5758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z7165 u52 52),Z2461,Z2461⟩,Z3589⟩,⟨⟨Z657,(R Z5004 u78 78),Z657,Z657⟩,⟨Z1899,Z5825,Z1899,Z1899⟩,⟨Z2662,Z7408,Z2662,Z2662⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4382 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1032 22),Z5473,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u121 Z2117 121),(R (R Z6835 u24 24) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),(R (R Z7633 u24 24) u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4708,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5573 u93 93),Z1373,Z1373⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6993 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3359,(R Z7830 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z529,Z4875,Z529,Z529⟩,⟨(R u100 Z1741 100),Z5774,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2538 121),(R Z7213 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩,⟨⟨(R u71 Z736 71),(R Z5020 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u46 Z1929 46),Z5850,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2735,(R Z7444 u28 28),Z2735,Z2735⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5493,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6875,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7702 u24 24),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4749 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1430,Z5716,Z1430,Z1430⟩,⟨Z2404,Z7054,Z2404,Z2404⟩,Z3420⟩,⟨⟨Z561,Z4895,Z561,Z561⟩,⟨(R Z1788 u36 36),Z5790,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2596,(R (R Z7253 u28 28) u108 108),Z2596,Z2596⟩,Z3722⟩,⟨⟨Z780,(R Z5036 u78 78),Z780,Z780⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨Z2830,(R Z7483 u108 108),Z2830,Z2830⟩,Z4020⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4582,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5533 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2234,(R Z6897 u108 108),Z2234,Z2234⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7733 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4817 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5735,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2437,(R Z7097 u28 28),Z2437,Z2437⟩,Z3503⟩,⟨⟨(R Z598 u108 108),(R Z4963 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1857 100),Z5807,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2642,(R Z7297 u28 28),Z2642,Z2642⟩,Z3786⟩,⟨⟨(R u65 Z847 65),(R Z5053 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2862,(R Z7522 u28 28),Z2862,Z2862⟩,(R (R Z4065 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4334,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5461,Z961,Z961⟩,⟨Z2072,(R Z6808 u28 28),Z2072,Z2072⟩,⟨Z2914,(R (R Z7593 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z304 7),Z4650,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5556 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2266 u36 36),(R Z6957 u52 52),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3321,(R Z7787 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u90 Z486 90),Z4863,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1701 65),Z5762,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z7172 u52 52),Z2489,Z2489⟩,Z3613⟩,⟨⟨Z705,(R Z5008 u78 78),Z705,Z705⟩,⟨Z1905,Z5829,Z1905,Z1905⟩,⟨Z2693,Z7416,Z2693,Z2693⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4396 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),Z5477,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2125 121),(R Z6839 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),(R Z7646 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4732,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,(R Z5580 u93 93),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3378,(R Z7842 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z543,Z4882,Z543,Z543⟩,⟨(R u100 Z1750 100),Z5778,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2547 121),(R Z7223 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R u71 Z745 71),(R Z5024 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨Z2757,(R Z7450 u28 28),Z2757,Z2757⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5497,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6885,Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R Z7711 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4803,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5722,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2422,(R Z7064 u108 108),Z2422,Z2422⟩,Z3427⟩,⟨⟨Z575,Z4900,Z575,Z575⟩,⟨(R u100 Z1793 100),Z5794,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2610 u122 122),(R Z7261 u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3732⟩,⟨⟨(R Z806 u78 78),(R Z5040 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1987 7),Z6731,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,(R Z7490 u24 24),Z2838,Z2838⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4592,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5540 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2238 u108 108),Z6903,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7742 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1604 u96 96),Z5742,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2444,(R (R Z7124 u24 24) u108 108),Z2444,Z2444⟩,Z3512⟩,⟨⟨Z620,(R (R Z4969 u78 78) u93 93),Z620,Z620⟩,⟨(R (R u100 Z1866 100) u108 108),Z5811,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2646,(R Z7309 u24 24),Z2646,Z2646⟩,Z3803⟩,⟨⟨(R u65 Z854 65),(R Z5420 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2866,(R Z7559 u52 52),Z2866,Z2866⟩,(R Z4084 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33055 ok33055)
