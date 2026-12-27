import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s38763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 6272631663363885400096) (lf 57349)) (node (lf 11611185315) (lf 8043645190834743672856) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 9150449853951027707962) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 1103490771497566246) (lf 6913024067) (lf 6913024067))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 999900283755282474) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 7896026213243641315372) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 8486466149786613104704) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291503) (lf 7453205256490795139080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 1116992771199516683) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 8486529189186280128556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8043744303020015894674) (lf 8265123241897275113548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 6272568601973985820684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832328845) (lf 1035951066443415563) (lf 14832328845) (lf 14832328845)) (node (lf 35738356211759) (lf 9372062981116543303732) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275482) (lf 9372063008604333998182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 7453178242589612261398) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597573) (lf 3408215) (lf 7674638256163890004000) (lf 1597573)) (node (lf 1368103) (lf 8043699234030272217112) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8043735281518988918842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 134706147819630) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957193) (lf 1026904284635267079) (lf 104465953521726) (lf 1140957193)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301381) (lf 7822338331533634011208) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 828755799051681800) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1008911876090232843) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 7379562419573154644020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986733143) (lf 8486466160781729382484) (lf 7986733143) (lf 7986733143)) (node (lf 141304358887647) (lf 828750301761896460) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1564833) (lf 7527046284777389129752) (lf 1564833) (lf 1564833)) (node (lf 35738356162593) (lf 8486367065097252634678) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 134702523580428) (lf 14832853197) (lf 14832853197)) (node (lf 3326241) (lf 747680008495218710) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 7674611236765148987428) (lf 9463472261)) (node (lf 11879637129) (lf 8486466127796380549144) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 9371954898024021098554) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 981879282806915079) (lf 936853183077679166) (lf 10134659219)) (node (lf 3691421747) (lf 9150485875051465343020) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 8265105225299742343240) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 1071957875511640072) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715094462601) (lf 981896874993221643) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 7822338320538517733428) (lf 16711688377) (lf 16711688377)) (node (lf 1108003719927611542) (lf 9372062998708729348180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 765688909446594572) (lf 3187075) (lf 3187075))) (node (node (lf 1319065) (lf 8043591147639215128600) (lf 1319065) (lf 1319065)) (node (lf 5570617411) (lf 9371864823832450269238) (lf 5570617411) (lf 5570617411)) (node (lf 69825364418639) (lf 1103473178237517846) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9739988966106397196292) (lf 3391859) (lf 891813892429758502) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 9372062965723380514840) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047028745) (lf 8043699256020504772672) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 7010438362724686807048) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268876947) (lf 981883680853491723) (lf 10268876947) (lf 10268876947)) (node (lf 29140480991253) (lf 9371900847131911159852) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107603027) (lf 9150620998433449492552) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 5903624713299868942348) (lf 17114800375) (lf 17114800375))) (node (node (lf 1532059) (lf 1144030862041055243) (lf 1532059) (lf 1532059)) (node (lf 855787295844155546) (lf 9150548929844295155764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120868937) (lf 8412724223781565628506) (lf 8120868937) (lf 8120868937)) (node (lf 3178765) (lf 909804097522712588) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 9150404799263056248856) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904130) (lf 8412724203990356328502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 53332689952801) (lf 134702523744288) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 7674584209669826576410) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 7453223284083444187168) (lf 548869)) (node (lf 125905692565667) (lf 9150449835259330035736) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8265042167208377647162) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1103486373719425066) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 3539327) (lf 8191291210914331230250) (lf 112711552835717)) (node (lf 97318390243469) (lf 8486322023603420708908) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 8412697187890150195264) (lf 5436448843) (lf 5436448843)) (node (lf 2089199) (lf 6493992579054663139336) (lf 2089199) (lf 2089199))) (node (node (lf 10256777044238889312262) (lf 918836583665713163) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544503480342) (lf 9371981911925203976236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1531270608053633044) (lf 8412724216084984234060) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105533) (lf 7453160222693544607756) (lf 2105533) (lf 2105533))) (node (node (lf 12684894349) (lf 1035953265466703883) (lf 12684894349) (lf 12684894349)) (node (lf 106115691405495) (lf 7896044233139708969014) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350219) (lf 1103466580228128776) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 828750302432985110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106663500726404) (lf 3359067) (lf 8191210140623480274976) (lf 106663500726404)) (node (lf 10847144907794593103878) (lf 9150503878454858579992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 9371900854828492554298) (lf 127007083520195) (lf 127007083520195)) (node (lf 134155788370116) (lf 1103490773510832196) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 2214731785) (lf 1143997876691730443) (lf 936857586492899398) (lf 2214731785)) (node (lf 1450033) (lf 8043645201829859950636) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 8412634141893413404744) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 7674611221371986198536) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 1116998268757737483) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297269) (lf 8043645206227906461748) (lf 136901614297269) (lf 136901614297269)) (node (lf 47834326425623) (lf 8412697198885266473044) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 828753600296828940) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1826971) (lf 8264916047727113371672) (lf 1826971) (lf 1826971)) (node (lf 106115557171377) (lf 7896107283534492270646) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843421) (lf 1103492968776024076) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 7453250300183650320406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 7674638258362913259556) (lf 10000375941)) (node (lf 12416491657) (lf 8412697165899917639704) (lf 12416491657) (lf 12416491657)) (node (lf 7047028807) (lf 9371981919621785370682) (lf 7047028807) (lf 7047028807)) (node (lf 135805726941351) (lf 828739306377019400) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403111059) (lf 1026915279751708679) (lf 936856481612562500) (lf 10403111059)) (node (lf 3959840787) (lf 8043699245025388494892) (lf 3959840787) (lf 3959840787)) (node (lf 53331750395977) (lf 9371909869724328706120) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 7305793433487435923464) (lf 2007221) (lf 2007221))) (node (node (lf 101715631349897) (lf 1035940071326973963) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 8412634130898297126964) (lf 1531963) (lf 1531963)) (node (lf 5839167561) (lf 9150566962934502342742) (lf 5839167561) (lf 5839167561)) (node (lf 3318163) (lf 909828289194442764) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 9150395792063801491480) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 8412670160794827784246) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 1103489670912180246) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 999881587628425238) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 101166210678822) (lf 9740205143287027277830)) (node (lf 102266125508770) (lf 7527082324569524437036) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912455598217) (lf 9150503900445091135552) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040878251) (lf 675614717875765256) (lf 16040878251) (lf 16040878251))) (node (node (lf 14295408787) (lf 1035926877187244043) (lf 14295408787) (lf 14295408787)) (node (lf 169328347742228) (lf 8486466138791496826924) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151123) (lf 8043735291414593568844) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 6493920523659648335884) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 1026938369496236043) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 8486484157588052852788) (lf 12685107381) (lf 12685107381)) (node (lf 6510157849) (lf 9150612001129799385178) (lf 6510157849) (lf 6510157849)) (node (lf 3293453) (lf 828744804740546580) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 7527109335172172431384) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 9150611981338590085174) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345490641) (lf 1103503965234642976) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 7453250302382673575962) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 747685506053357600) (lf 286731)) (node (lf 12148056197) (lf 7896107267041817853976) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 7822338323837052616762) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1103503966308384816) (lf 15504007331) (lf 15504007331))) (node (node (lf 139271) (lf 864774695634010123) (lf 7674701315354766327856) (lf 139271)) (node (lf 846771849111306380) (lf 7379535393577343860780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996941) (lf 9150593972437638709312) (lf 5167996941) (lf 5167996941)) (node (lf 17248936113) (lf 7453223270889304653832) (lf 17248936113) (lf 17248936113))) (node (node (lf 12282175639) (lf 1026922976333217803) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 8264961099116549947444) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 8486529206778466173004) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753864720572) (lf 6125012663782550487052) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 846764701211852940) (lf 1117019159478976523) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200686117047) (lf 8486340043499488362550) (lf 140200686117047) (lf 140200686117047)) (node (lf 120410684874907) (lf 1103478674856214536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 6493992586751244533782) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 936836690403262496) (lf 2483101701)) (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 126457260597442) (lf 9150548933142830039098) (lf 126457260597442) (lf 126457260597442)) (node (lf 1892455) (lf 1103496271203270726) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 114361558171728) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 9371810775139363586092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 7896161336625625464904) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7453277314084833198088) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 963880277192015879) (lf 2214797333) (lf 2214797333)) (node (lf 12416639129) (lf 7527172400960118521908) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 8486511196778003169364) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249067233) (lf 8191102043237306908684) (lf 17249067233) (lf 17249067233))) (node (node (lf 999903581619568790) (lf 9371720692151699734552) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9445602264933595545760) (lf 9150485880549023481910) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1826911) (lf 1103469879568367636) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7453277321781414592534) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 7453340379872779288612) (lf 13221666949)) (node (lf 101166211170440) (lf 8486511163792654336024) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 7896107289032050409536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 828743704423596040) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161240211) (lf 1144008871808172043) (lf 999913473465630800) (lf 14161240211)) (node (lf 12148170899) (lf 9150503889449974857772) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502259728) (lf 9371927884122838220872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278472) (lf 963886874261880843) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414164371814563866) (lf 8265096207105371308084) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120967255) (lf 9150593984532266614870) (lf 8120967255) (lf 8120967255)) (node (lf 3547567) (lf 7453340366678639755276) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454617) (lf 7379517368183718068248) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 8043744286519220420662) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1103473178505953306) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359031) (lf 6493974574551758274586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490135177) (lf 3449251) (lf 8191246172719034187814) (lf 13490135177)) (node (lf 3288703019) (lf 8412526040109193527340) (lf 3288703019) (lf 3288703019)) (node (lf 114362699792520) (lf 8265096213702441074752) (lf 114362699792520) (lf 114362699792520)) (node (lf 15973761194) (lf 7674539163777948139528) (lf 15973761194) (lf 15973761194))) (node (node (lf 14295441557) (lf 864791188308672523) (lf 14295441557) (lf 14295441557)) (node (lf 101716973625493) (lf 8412697176895033917484) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7305577262904345001996) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 1008926169741606919) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 8486511179185817124916) (lf 12953559213) (lf 12953559213)) (node (lf 12691792315561036808216) (lf 9150612004428334268512) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244303) (lf 828752501322055700) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 8264979098121896673304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 9372062982216054931510) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942032) (lf 1103486373316771876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 8781415875692177211418) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 765699904562872352) (lf 548899)) (node (lf 125906229502117) (lf 9150485864056349065240) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 8412634134196832010298) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139264549) (lf 134703463465030) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647179) (lf 954846689523597323) (lf 8191291214212866113584) (lf 647179)) (node (lf 4228259887) (lf 8264979109117012951084) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 9371972915721065496640) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181819056) (lf 7305658325498614562824) (lf 17181819056) (lf 17181819056))) (node (node (lf 14429642899) (lf 918839882200645643) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 7527109350565335220276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9372062994310682837068) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640382) (lf 7453178237092054122508) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990895282450497676) (lf 6715389545532692463640) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325179) (lf 7822284278442500816950) (lf 17114325179) (lf 17114325179)) (node (lf 990912328639266970) (lf 1103490769484300296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 7453223278585886048278) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 6494019616045590200356) (lf 4630618117)) (node (lf 11879637157) (lf 9371900836136794882072) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 9150566947541339553850) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 134704133898320) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 954857684640038919) (lf 882809987549134910) (lf 1812111379)) (node (lf 1450157) (lf 8043681230626878980140) (lf 1450157) (lf 1450157)) (node (lf 5302214727) (lf 8486457146985404858440) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 1035937872303685643) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 8412616116499787612212) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 9150611997831264501844) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018049) (lf 7010528436916257636364) (lf 17249018049) (lf 17249018049))) (node (node (lf 53330676293649) (lf 7379508360984463310872) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 69825498701903) (lf 1103490770289606676) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326251) (lf 101165136936982) (lf 3326251) (lf 3326251)))) (node (node (node (lf 319495) (lf 3309935) (lf 828755801064947750) (lf 319495)) (node (lf 32438613270563) (lf 9150611964845915668504) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 6051207670890045292552) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122323) (lf 900818886352863243) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 8265096202707324796972) (lf 12550824099) (lf 12550824099)) (node (lf 15101206729) (lf 9371954905720602493000) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 999873891047030792) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270046982567772170) (lf 1026937269984591879) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911276699) (lf 8043744285419708792884) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120885273) (lf 9371972927815693402198) (lf 8120885273) (lf 8120885273)) (node (lf 3227913) (lf 8191246158425383026700) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 8043600154838469885976) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 9150548930943806783542) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621479638) (lf 1103489671180615706) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522871) (lf 720660609754202138) (lf 3522871) (lf 3522871)))) (node (node (node (lf 352267) (lf 3187075) (lf 7674638261661448142890) (lf 352267)) (node (lf 3288703013) (lf 7084369473998944649260) (lf 3288703013) (lf 3288703013)) (node (lf 99739700883462732043010058) (lf 9371900858127027437632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827437) (lf 6272613635771236352008) (lf 827437) (lf 827437))) (node (node (lf 14295408773) (lf 981884780365135883) (lf 14295408773) (lf 14295408773)) (node (lf 9002857884217955877012) (lf 8412724198492798189612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 8412679180088710447180) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 666609717644263436) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14832378011) (lf 1117012562409111563) (lf 14832378011) (lf 14832378011)) (node (lf 1548461) (lf 9150611980239078457396) (lf 1548461) (lf 1548461)) (node (lf 1794139) (lf 9372063005305799114848) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 936849887495585812) (lf 3178773) (lf 3178773))) (node (node (lf 29140078338053) (lf 9371783742546483036184) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 7896071256936496496698) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564843680) (lf 1103478676869480486) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260741) (lf 909828290133966874) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 6493992592248802672672) (lf 90117)) (node (lf 12148056227) (lf 8265006119719660945432) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 7527172404258653405242) (lf 125908377247941) (lf 125908377247941)) (node (lf 13060754226330580041762) (lf 1103503965637296166) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 7231979454286396899370) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 8043600165833586163756) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860459299010) (lf 9150548936441364922432) (lf 119860459299010) (lf 119860459299010)) (node (lf 1648378493358686254) (lf 7674566185375712411656) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 47832447000599) (lf 1144014369366392843) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 8412697194487219961932) (lf 1744981) (lf 1744981)) (node (lf 140754200461496) (lf 6493929530858903093260) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805747853) (lf 1117015860944044039) (lf 10805747853) (lf 10805747853)) (node (lf 69823350956087) (lf 7379535399074901999670) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 1103458883646619656) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 6051252714582900473878) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3178841) (lf 7305766425083811184672) (lf 1335443)) (node (lf 56628540137507) (lf 8265060162915189489688) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821732469624815622) (lf 8265096210403906191418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1103489673596534846) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 1026904284635267083) (lf 891820490707484740) (lf 2214731789)) (node (lf 4228243495) (lf 7527136367765052981292) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 7896125307828606435400) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 7010528434717234380808) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 1026926274868150279) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 7527136372163099492404) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054807) (lf 9150548947436481200212) (lf 6376054807) (lf 6376054807)) (node (lf 140203773386943) (lf 8781370831999322030092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1826977) (lf 7822194189957278826520) (lf 1826977) (lf 1826977)) (node (lf 175926223028272) (lf 9150449851752004452406) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810651) (lf 1103486371706159116) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 6494019608349008805910) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 7010555471708161441828) (lf 10000343173)) (node (lf 12416508041) (lf 9150548914451132366872) (lf 12416508041) (lf 12416508041)) (node (lf 5436416071) (lf 9150611983537613340730) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 6051162634893771505672) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 999903577860980798) (lf 10403094675)) (node (lf 3959857203) (lf 9371846803936382615596) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 8412679177889687191624) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7231979435594699227144) (lf 2040053) (lf 2040053))) (node (node (lf 88520954912905) (lf 1008918473160097799) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184537) (lf 7896125296833490157620) (lf 136902151184537) (lf 136902151184537)) (node (lf 1108007568553853078) (lf 8265123247394833252438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139))) (node (node (lf 1581217) (lf 8264952076524132401176) (lf 1581217) (lf 1581217)) (node (lf 13356277955) (lf 7896161326730020814902) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756520526) (lf 1103478675795738646) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244337) (lf 891795196571336726) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 909828290939273254) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 8265060184905422045248) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 7305586267904576503816) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516071190675) (lf 1008905279020367879) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856932) (lf 8043744281021662281772) (lf 169328347856932) (lf 169328347856932)) (node (lf 5704933443) (lf 9371981927318366765128) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1794203) (lf 981902372551442443) (lf 1794203) (lf 1794203)) (node (lf 846779546229620890) (lf 9371909858729212428340) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5704851481) (lf 9150593986731289870426) (lf 5704851481) (lf 5704851481)) (node (lf 3195149) (lf 8781650055176219508748) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 9371765728147973521432) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8486511180285328752694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510223393) (lf 1103486373048336416) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 828753601236353050) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 828753601639006240) (lf 155655)) (node (lf 12148121765) (lf 9371810764144247308312) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 8412616119798322495546) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 134702523875376) (lf 15369789603) (lf 15369789603))) (node (node (lf 13758734477) (lf 774702701744422923) (lf 855785096081817648) (lf 13758734477)) (node (lf 846773498580123812) (lf 9150404810258172526636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921869) (lf 9150566950839874437184) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 828752500516749320) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238822162438) (lf 954865381221548043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091763) (lf 9372062976718496792620) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 8486511192379956658252) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 8191029985643268849676) (lf 2007261) (lf 2007261))) (node (node (lf 14832377997) (lf 1117018059967332359) (lf 14832377997) (lf 14832377997)) (node (lf 12953575611) (lf 8043618185729653817398) (lf 12953575611) (lf 12953575611)) (node (lf 121510733373595) (lf 1103469878763061256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3391835) (lf 855771897110446112) (lf 1089541)) (node (lf 10847144912193109417990) (lf 9371864807339775852568) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 8265105217603160948794) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155788370084) (lf 1103496271069052996) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 3288473609) (lf 810742494416699403) (lf 999907981276201030) (lf 3288473609)) (node (lf 35737416605713) (lf 8265006130714777223212) (lf 35737416605713) (lf 35737416605713)) (node (lf 990906280989769868) (lf 8486421118188385828936) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1666396739890462770) (lf 765686710423339016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797335) (lf 1144019866924613643) (lf 2214797335) (lf 2214797335)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 9150566961834990714964) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708313116862) (lf 7010510422517748121612) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1564823) (lf 8412490000317058220056) (lf 1564823) (lf 1564823)) (node (lf 106115288670369) (lf 8265042165009354391606) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 1103496267310956556) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 7674611229068567592982) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 855785095276511268) (lf 11074117765)) (node (lf 12416589961) (lf 8486484142194890063896) (lf 12416589961) (lf 12416589961)) (node (lf 4899528713) (lf 9372062984415078187066) (lf 4899528713) (lf 4899528713)) (node (lf 131407143297191) (lf 7010393326728413020168) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 936857581124190278) (lf 12013723795)) (node (lf 12282405043) (lf 8265060173910305767468) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 8265123239698251857992) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 1117004865827602439) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 9150503893848021368884) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885333) (lf 9371927891819419615318) (lf 8120885333) (lf 8120885333)) (node (lf 3326211) (lf 999900281742016524) (lf 3326211) (lf 3326211))) (node (node (lf 12953329817) (lf 9371756720948718764056) (lf 12953329817) (lf 12953329817)) (node (lf 13624729795) (lf 8486457137089800208438) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 1103490770423824406) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424565) (lf 6051252716781923729434) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10268778629) (lf 3375481) (lf 1071957877524906022) (lf 10268778629)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 114362699792580) (lf 9371864829330008408128) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040681643) (lf 5903651732698609958920) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136283283) (lf 1116991671687872523) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 9150548925446248644652) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586627) (lf 8265096220299510841420) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 828743704692031500) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 1035945568885194763) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 9150566944242804670516) (lf 12685107373) (lf 12685107373)) (node (lf 8120967193) (lf 9371972930014716657754) (lf 8120967193) (lf 8120967193)) (node (lf 3326221) (lf 675621314945531924) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 7822257240352062128152) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 9371972910223507357750) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 134700912672800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 7674611231267590848538) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 828755800662294560) (lf 548875)) (node (lf 15369412773) (lf 8265042148516679974936) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 7896125300132025040954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859779) (lf 134701986414640) (lf 1859779) (lf 1859779))) (node (node (lf 385041) (lf 900803493189844999) (lf 855780693203468336) (lf 385041)) (node (lf 846773498580074636) (lf 7527109346167288709164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 7674584199774221926408) (lf 16040730801) (lf 16040730801))) (node (node (lf 14429659287) (lf 1035930175722176523) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 8412535051706494795828) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 9150611993433217990732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089087) (lf 6272586616372495335436) (lf 2089087) (lf 2089087))) (node (node (lf 990879889287708812) (lf 1144040757645852683) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114341567) (lf 9150422830154240180278) (lf 17114341567) (lf 17114341567)) (node (lf 999920078253867210) (lf 134702523547656) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 828752501456273430) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1071944679627227168) (lf 4630585349)) (node (lf 15503646887) (lf 8412670144302153367576) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 9371909862027747311674) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61029942616163) (lf 134703462809670) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 5436219409) (lf 900814488306286599) (lf 122058139566174) (lf 5436219409)) (node (lf 1369129474381430800) (lf 7527172396562072010796) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465223) (lf 8043735289215570313288) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 792708308187611144) (lf 2007219) (lf 2007219))) (node (node (lf 1677893641) (lf 963880277192015883) (lf 1677893641) (lf 1677893641)) (node (lf 16711622839) (lf 7822320306140008218676) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067201) (lf 747674510937079820) (lf 17249067201) (lf 17249067201))) (node (node (lf 1318945) (lf 6715425574329711493144) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 9371846809433940754486) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690034775) (lf 1103472078591655956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 7674638250666331865110) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 7674701308757696561188) (lf 13221798021)) (node (lf 101166882275464) (lf 9150593950447406153752) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 666607518621007880) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7748434236364146507923) (lf 819754091852234763) (lf 1071978764487688286) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 9371864818334892130348) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 8412724213885960978504) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 891787499989942280) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635262088) (lf 981901273039798283) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1414162721943142426) (lf 8412670159695316156468) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510272537) (lf 9371954913417183887446) (lf 6510272537) (lf 6510272537)) (node (lf 3383707) (lf 8191210129628363997196) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 7527091320773662916632) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 8265105215404137693238) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 1103478676064174106) (lf 14967070935) (lf 14967070935)) (node (lf 3408183) (lf 7010483408616565243930) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109961364447364) (lf 3473785) (lf 999890383721447462) (lf 109961364447364)) (node (lf 24741897609229) (lf 9150395803058917769260) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699776136) (lf 8412670166292385923136) (lf 114362699776136) (lf 114362699776136)) (node (lf 15973564586) (lf 8191047997842755108872) (lf 15973564586) (lf 15973564586))) (node (node (lf 117108257235077) (lf 900819985864507403) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 8486484153190006341676) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7453151215494289850380) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797013) (lf 1008926169741606923) (lf 10805797013) (lf 10805797013)) (node (lf 1581245) (lf 9150593965840568942644) (lf 1581245) (lf 1581245)) (node (lf 12691900401952093700120) (lf 9371972933313251541088) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 8412553050711841521688) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 7379562422871689527354) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 1103492970386636836) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178821) (lf 7674638252865355120666) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 828759099197227040) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 9371846792941266337816) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 9150503897146556252218) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778806309) (lf 134704134553680) (lf 6778806309) (lf 6778806309))) (node (node (lf 385031) (lf 981868287690473479) (lf 999895881279586352) (lf 385031)) (node (lf 7449485359) (lf 8412553061706957799468) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 9150620994035402981440) (lf 114912724082829) (lf 114912724082829)) (node (lf 15973613744) (lf 747672311913824264) (lf 15973613744) (lf 15973613744))) (node (node (lf 118209782145171) (lf 954868679756480523) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8264979113515059462196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151175) (lf 8043744303011894837332) (lf 5839151175) (lf 5839151175)) (node (lf 1720444884563509310) (lf 8191048000041778364428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990895282853150860) (lf 6862963498122637312024) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114325175) (lf 7896071254737473241142) (lf 17114325175) (lf 17114325175)) (node (lf 999919527894007962) (lf 1103496267042521096) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211553) (lf 7674584207470803320854) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 7010528450110397169700) (lf 2483200005)) (node (lf 12416508069) (lf 8043744270026546003992) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 8412724206189379584058) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 134705073422430) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570207763) (lf 954857684640038923) (lf 8191246185913173721150) (lf 5570207763)) (node (lf 12953460909) (lf 8265042159511796252716) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 9150539933640156676168) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 936849886690279432) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 1144024264971190283) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 8486403092794760036404) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951430) (lf 9371972926716181774420) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105569) (lf 7305676342096147333132) (lf 2105569) (lf 2105569))) (node (node (lf 1297071879269580816) (lf 7527082313574408159256) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4765294659) (lf 8412634131997808754742) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 134700107366420) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 7305766419586253045782) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3342703) (lf 828759099599880230) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9371972893730832941080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047094345) (lf 9371846814931498893376) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 6272568599774962565128) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801155093) (lf 918833285130780683) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 8412670155297269645356) (lf 12550824083) (lf 12550824083)) (node (lf 123159329734856) (lf 8486529204579442917448) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798679) (lf 1071931485487693832) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064574753816586) (lf 1026937269984591883) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015911211163) (lf 8265105214304626065460) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510256201) (lf 9150621006130030886998) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 891789699013197836) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 8264961083723387158552) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 9371909859828724056118) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 1103472079396962336) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 3219847) (lf 855785095679164458) (lf 614411)) (node (lf 11068262641749675245580) (lf 7379517379178834346028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175202411205714526218) (lf 8043744292016778559552) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 630829) (lf 828750301493461000) (lf 630829) (lf 630829))) (node (node (lf 14295670933) (lf 1008906378532012043) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424645268) (lf 8486511174787770613804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 8486466156383682871372) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477940) (lf 8781316788803793485836) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10403094669) (lf 1144034160575987723) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 9150621013826612281444) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 855765300040679444) (lf 3195157) (lf 3195157))) (node (node (lf 55528894341157) (lf 7379562404179991855128) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 8265006138411358617658) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430625952) (lf 134702523793446) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342661) (lf 7453340374375221149722) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 828752502127362080) (lf 155653)) (node (lf 15369281699) (lf 8412580072309605793816) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 7822320309438543102010) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 134701315325990) (lf 15504023779) (lf 15504023779))) (node (node (lf 11610988677) (lf 3441023) (lf 7674701312056231444522) (lf 11610988677)) (node (lf 95119232770189) (lf 8264961094718503436332) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9371909865326282195008) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 720650714149552136) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10256632912558071889926) (lf 864793387331960843) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512784544503578646) (lf 9371972904725949218860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933397) (lf 9150566957436944203852) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 828744804203675660) (lf 2105589) (lf 2105589))) (node (node (lf 12684894357) (lf 1117015860944044043) (lf 12684894357) (lf 12684894357)) (node (lf 69823216705591) (lf 7527109351664846848054) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558295504352788506) (lf 1103463281693196296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 6272613643467817746454) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7453340377673756033056) (lf 1597587)) (node (lf 56628540203047) (lf 8412634115505134338072) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 8412670162993851039802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134550210374361710628) (lf 1103503967247908926) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473613) (lf 1035911484024225803) (lf 936856486981271620) (lf 3288473613)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301325) (lf 8043699260418551283784) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7231889363602151653384) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 1026926274868150283) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 7822284277342989189172) (lf 12416639157) (lf 12416639157)) (node (lf 5839052823) (lf 9371909876321398472788) (lf 5839052823) (lf 5839052823)) (node (lf 1153061708850118878) (lf 6272631652368769122316) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1269911) (lf 7895981166252251250712) (lf 1269911) (lf 1269911)) (node (lf 175926223028256) (lf 7527172402059630149686) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305045) (lf 1103489670241091596) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 7010528442413815775254) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 7231916400593078714404) (lf 11074084997)) (node (lf 12416589989) (lf 9371909843336049639448) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 9371972912422530613306) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 6272523563778688778248) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 1008900880973791239) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 3959873587) (lf 7822338316140471222316) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 8486466154184659615816) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 7305766411889671651336) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349909) (lf 1008918473160097803) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 8043699249423435006004) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 8412697199984778100822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 7674638245168773726220) (lf 3227907) (lf 3227907))) (node (node (lf 1843361) (lf 8412526029114077249560) (lf 1843361) (lf 1843361)) (node (lf 13624713411) (lf 8043735279319965663286) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 134702523662358) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309873) (lf 8781541974282720559126) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 936849888703545382) (lf 9740205138888510980100)) (node (lf 12550774955) (lf 7084360466799689891884) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 8412634137495366893632) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598295112) (lf 7453160220494521352200) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 117108257235091) (lf 1008905279020367883) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347856916) (lf 8265105209906579554348) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107619411) (lf 9372062992111659581512) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1008923970718318599) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 8265123228703135580212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120868889) (lf 9371954915616207143002) (lf 8120868889) (lf 8120868889)) (node (lf 3244301) (lf 1071933684510949388) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 7084387477402337886232) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 9150593966940080570422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457250336) (lf 1103489671583268896) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 7231889373497756303386) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3457357) (lf 7010510433512864399392) (lf 286727)) (node (lf 11611185285) (lf 7527172385566955733016) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 9150485882748046737466) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 1103486374122078256) (lf 1892579) (lf 1892579))) (node (node (lf 112161729912964) (lf 819738698689216523) (lf 101166881767472) (lf 112161729912964)) (node (lf 792728653582860428) (lf 9371765739143089799212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167996997) (lf 8412724209487914467392) (lf 5167996997) (lf 5167996997)) (node (lf 17114718439) (lf 7010501413119470108680) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615582834835) (lf 963872580610506763) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 7084369478396991160372) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 9150593979034708475980) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 8781325796003048243212) (lf 2007229) (lf 2007229))) (node (node (lf 12684796045) (lf 1117018059967332363) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117051) (lf 8264979114614571089974) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245066955) (lf 1103472077786349576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 720658410730946582) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7453367399271520305184) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7896161310237346398232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 1103503967650562116) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 108864000032838) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990904631520952460) (lf 9150503904843137646664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 7010555456314998652936) (lf 2023669) (lf 2023669))) (node (node (lf 1677910025) (lf 918844280247222279) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719513) (lf 8412580087702768582708) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 9371927890719907987540) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249067257) (lf 7305658327697637818380) (lf 17249067257) (lf 17249067257))) (node (node (lf 1826967) (lf 8486276976612030644248) (lf 1826967) (lf 1826967)) (node (lf 7121298999747529801888) (lf 8412616117599299239990) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1810645) (lf 134699570495500) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 8191120063133374562326) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539303) (lf 101166076461092) (lf 13221601413)) (node (lf 101166882275492) (lf 9371927857734559154200) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259986953) (lf 7527172407557188288576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846534) (lf 5534689829625983565832) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14161207443) (lf 1035922479140667403) (lf 999907975907491910) (lf 14161207443)) (node (lf 12550840499) (lf 8412634126500250615852) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 8412697192288196706376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 7674728314962298044424) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302635278484) (lf 1117004865827602443) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1414164371814629418) (lf 9371864822732938641460) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5839167513) (lf 8412724221582542372950) (lf 5839167513) (lf 5839167513)) (node (lf 3350935) (lf 101164465848332) (lf 3350935) (lf 3350935))) (node (node (lf 15100813465) (lf 6863008534118911098904) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 9150539923744552026166) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 1103503964563554326) (lf 15101321431) (lf 15101321431)) (node (lf 3473717) (lf 6125039693076896153626) (lf 3473717) (lf 3473717)))) (node (node (node (lf 110511187370117) (lf 3408249) (lf 7305766428382346068006) (lf 110511187370117)) (node (lf 26941055131685) (lf 8043591158634331406380) (lf 26941055131685) (lf 26941055131685)) (node (lf 936859236700815496) (lf 7896161332227578953792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15235375275) (lf 6051225685288554807304) (lf 15235375275) (lf 15235375275))) (node (node (lf 10268876933) (lf 1144013269854748683) (lf 10268876933) (lf 10268876933)) (node (lf 103916265447589) (lf 9371909854331165917228) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 8412670172889455689804) (lf 6107586579) (lf 6107586579)) (node (lf 17114783927) (lf 7010429357724455305228) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 1117010363385823243) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 9371927873127721943092) (lf 1548475) (lf 1548475)) (node (lf 8120770585) (lf 9372063002007264231514) (lf 8120770585) (lf 8120770585)) (node (lf 3162383) (lf 6272586620770541846548) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 7896044216647034552344) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 9150620988537844842550) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890896033) (lf 1103473179177041956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506497) (lf 8191120065332397817882) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 7231889376796291186720) (lf 286739)) (node (lf 15369281669) (lf 8412616101106624823320) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 8043699252721969889338) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859747) (lf 134702926594110) (lf 1859747) (lf 1859747))) (node (node (lf 647185) (lf 900803493189845003) (lf 7674728336952530599984) (lf 647185)) (node (lf 3288719403) (lf 7822257251347178405932) (lf 3288719403) (lf 3288719403)) (node (lf 5167947789) (lf 8486529200181396406336) (lf 5167947789) (lf 5167947789)) (node (lf 17248690353) (lf 828753600028393480) (lf 17248690353) (lf 17248690353))) (node (node (lf 118209782161559) (lf 1116994970222805003) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 9150404814656219037748) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 9371972922318135263308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 828747003226963980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990895282853200020) (lf 1144050653250650123) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325111) (lf 7379562420672666271798) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 1103486371437723656) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 7010501420816051503126) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3211615) (lf 828753601907441700) (lf 1409392645)) (node (lf 127005875298467) (lf 8486457120597125791768) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200129735) (lf 8412697184591615311930) (lf 126458200129735) (lf 126458200129735)) (node (lf 57731273482279) (lf 1103512763877933126) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1204243) (lf 900814488306286603) (lf 130854232637544) (lf 1204243)) (node (lf 1369129474381414416) (lf 7822320301741961707564) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6376005711) (lf 8265096218100487585864) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 855785093397463048) (lf 2023651) (lf 2023651))) (node (node (lf 2214797321) (lf 1026930672914726919) (lf 2214797321) (lf 2214797321)) (node (lf 136901614297241) (lf 7896107282434980642868) (lf 136901614297241) (lf 136901614297241)) (node (lf 135804653068487) (lf 9371954912317672259668) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105593) (lf 6494019602851450667020) (lf 2105593) (lf 2105593))) (node (node (lf 35736342700049) (lf 6862999526919656341528) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933327044768) (lf 7822338321638029361206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69825498701915) (lf 134702523645972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 792716004769005590) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3244399) (lf 7453367401470543560740) (lf 73735)) (node (lf 101166882259080) (lf 9371954879332323426328) (lf 101166882259080) (lf 101166882259080)) (node (lf 7047028805) (lf 8412616123096857378880) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365720617126) (lf 5682272789415183171592) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1220629) (lf 837768490630152203) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 7896161321232462676012) (lf 12282388643) (lf 12282388643)) (node (lf 14027432137) (lf 8486511190180933402696) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1008922871206674439) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 8486457135990288580660) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120885321) (lf 8486529212276024311894) (lf 8120885321) (lf 8120885321)) (node (lf 3178761) (lf 855760901994168332) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 7822239225953552613400) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8412679167994082541622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 134702523695130) (lf 17114587355) (lf 17114587355)) (node (lf 3424567) (lf 7453205266386399789082) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3506553) (lf 8781650069469870669862) (lf 106507)) (node (lf 3020251173) (lf 9371756731943835041836) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 8486457142587358347328) (lf 1663051) (lf 1663051)) (node (lf 15168258218) (lf 693629116385280008) (lf 15168258218) (lf 15168258218))) (node (node (lf 117110136316053) (lf 918834384642424843) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 9150566939844758159404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 8043744298613848326220) (lf 14295916691) (lf 14295916691)) (node (lf 9372063017957162926262) (lf 7674512144379207122956) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10805797005) (lf 1026940568519524363) (lf 10805797005) (lf 10805797005)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 12691900407449786056728) (lf 9150621011627589025888) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3293455) (lf 828755799856988180) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338083) (lf 8486340027006813945880) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182403) (lf 7527136375461634375738) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564941984) (lf 1103503965503078436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195205) (lf 8191147086930162090010) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 7231916398394055458848) (lf 1204357)) (node (lf 125906229436549) (lf 7822338305145354944536) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 9371864826031473524794) (lf 56630687899719) (lf 56630687899719)) (node (lf 55531981545509) (lf 134705074077790) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647215) (lf 981868287690473483) (lf 891817192172601406) (lf 647215)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 9371981922920320254016) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753461969072) (lf 8781397851398063046664) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14429905047) (lf 963875879145439243) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 8412553066105004310580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151127) (lf 8265105231896812109908) (lf 5839151127) (lf 5839151127)) (node (lf 1720444884026638398) (lf 693631315408535564) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1319067) (lf 7084324427007554584600) (lf 1319067) (lf 1319067)) (node (lf 1144019871287689398) (lf 8265006136212335362102) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305051) (lf 1103503963624030216) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 11208532105) (lf 8265105198911463276568) (lf 11208532105) (lf 11208532105)) (node (lf 4899528773) (lf 8486511182484352008250) (lf 4899528773) (lf 4899528773)) (node (lf 61029808365607) (lf 134706147213416) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1812127763) (lf 963864884028997639) (lf 891817186803892286) (lf 1812127763)) (node (lf 1581233) (lf 8412616112101741101100) (lf 1581233) (lf 1581233)) (node (lf 7449731147) (lf 9371900862525073948744) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 954875276826345483) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 9150485879449511854132) (lf 16711622837) (lf 16711622837)) (node (lf 999917328870719638) (lf 9150621005030519259220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105537) (lf 7674611223571009454092) (lf 2105537) (lf 2105537))) (node (node (lf 1297089471455625232) (lf 7822230218754297856024) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5033730115) (lf 8486421108292781178934) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 1103469879702585366) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 855766399552307222) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3482023) (lf 855785095410728998) (lf 1122313)) (node (lf 10994466657705893576714) (lf 9150620972045170425880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436416009) (lf 7822338327135587500096) (lf 5436416009) (lf 5436416009)) (node (lf 66527500755017) (lf 6493929528659879837704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801122309) (lf 954862082686615563) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 8486457131592242069548) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 5534689831825006821388) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404369013426299748362) (lf 1035944469373550603) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 855787295844221098) (lf 8412679166894570913844) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967253) (lf 9371981935014948159574) (lf 8120967253) (lf 8120967253)) (node (lf 3293449) (lf 8781541968785162420236) (lf 3293449) (lf 3293449))) (node (node (lf 3422904355) (lf 8412535036313332006936) (lf 3422904355) (lf 3422904355)) (node (lf 55531042054213) (lf 8265123229802647207990) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 1103473178908606496) (lf 6510338129) (lf 6510338129)) (node (lf 3391803) (lf 7231862351899992031258) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3416479) (lf 909828291207708714) (lf 1155085)) (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 8265105220901695832128) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 7010483398720960593928) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1026920777309929483) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 9150548943038434689100) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 5903633720499123699724) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684845205) (lf 1026943867054456839) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 9150620987438333214772) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 9371981942711529554020) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7674755343157132083220) (lf 3227925) (lf 3227925))) (node (node (lf 55528894275589) (lf 7822284261949826400280) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377215173) (lf 8412580091001303466042) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 1103486373450989606) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8191210137324945391642) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7231862355198526914592) (lf 286725)) (node (lf 99517413499043) (lf 8486367048604578218008) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 7896107285733515526202) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876195) (lf 1103512761730449446) (lf 1876195) (lf 1876195))) (node (node (lf 13758472325) (lf 3506559) (lf 855777394668585002) (lf 13758472325)) (node (lf 103915460059277) (lf 8412535047308448284716) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 8265123235300205346880) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 6272631650169745866760) (lf 1958119) (lf 1958119))) (node (node (lf 10256777027746147745798) (lf 900822184887795723) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437512780695877238806) (lf 9150620983040286703660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704818709) (lf 9371927886321861476428) (lf 5704818709) (lf 5704818709)) (node (lf 2105565) (lf 7010438364923710062604) (lf 2105565) (lf 2105565))) (node (node (lf 14832378005) (lf 1144037459110920203) (lf 14832378005) (lf 14832378005)) (node (lf 69823216672815) (lf 7822257256844736544822) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765570287405265141786) (lf 1103464381204840456) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 6493974572352735019030) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3342681) (lf 7674701306558673305632) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8486421091800106762264) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497987) (lf 9150539925943575281722) (lf 118210990497987) (lf 118210990497987)) (node (lf 125909316706469) (lf 134702925938750) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957261) (lf 1116976278524854283) (lf 107764488405060) (lf 5435957261)) (node (lf 7449600047) (lf 7896071249239915102252) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989769924) (lf 8265060189303468556360) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 7453250292487068925960) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 1035933474257109003) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 7896071253637961613364) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641470487) (lf 8265123246295321624660) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708850118846) (lf 7010501415318493364236) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1564827) (lf 8043555118842196099096) (lf 1564827) (lf 1564827)) (node (lf 175926222913568) (lf 7822320307239519846454) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305037) (lf 1103490769752735756) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 7231889371298733047830) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 7453277329477995986980) (lf 13221568645)) (node (lf 11879620745) (lf 8265123213309972791320) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 9150620990736868098106) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214755541699262988326) (lf 6493884492663606050824) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 891820485338775620) (lf 14161191059)) (node (lf 3959840803) (lf 7896125292435443646508) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412361) (lf 9150548940839411433544) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 855758702970912776) (lf 2007253) (lf 2007253))) (node (node (lf 101715094446217) (lf 1026932871938015243) (lf 101715094446217) (lf 101715094446217)) (node (lf 9150449853405433594008) (lf 8265060178308352278580) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510272597) (lf 8486484176279750525014) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 882806691430170636) (lf 3260675) (lf 3260675))) (node (node (lf 15100813465) (lf 8486313005409049673752) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 1103486372377247766) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375413) (lf 8191264178321450680342) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3539315) (lf 999900283486847014) (lf 9740205143286557491204)) (node (lf 12550758563) (lf 7379508371979579588652) (lf 12550758563) (lf 12550758563)) (node (lf 114912455614601) (lf 8486421113790339317824) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040878283) (lf 7674521149379438624776) (lf 16040878283) (lf 16040878283))) (node (node (lf 12147925139) (lf 1026919677798285323) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 8412679162496524402732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151171) (lf 7896161338824648720460) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1008923970718318603) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 8412697181293080428596) (lf 12953559227) (lf 12953559227)) (node (lf 8120967241) (lf 8486529214475047567450) (lf 8120967241) (lf 8120967241)) (node (lf 3260685) (lf 5903633724897170210836) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 7379535382582227583000) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212113) (lf 1103492970118201376) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 7305676349792728727578) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7305658338692754096160) (lf 155659)) (node (lf 15369347237) (lf 7822320290746845429784) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 9371846811632964010042) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 1103489672657010736) (lf 15504007363) (lf 15504007363))) (node (node (lf 139275) (lf 837753097467133963) (lf 7231979457584931782704) (lf 139275)) (node (lf 846773498580123788) (lf 7084387488397454164012) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 42336231399437) (lf 8486511185782886891584) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936145) (lf 7231862342004387381256) (lf 17248936145) (lf 17248936145))) (node (node (lf 118207768879251) (lf 981886979388424203) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 7379517383576880857140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364932) (lf 9371954907919625748556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 5903651734897633214476) (lf 1810621) (lf 1810621))) (node (node (lf 14832279693) (lf 1144039658134208523) (lf 14832279693) (lf 14832279693)) (node (lf 12953575607) (lf 8412553067204515938358) (lf 12953575607) (lf 12953575607)) (node (lf 122610245001371) (lf 1103473177297993736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 6272631657866327261206) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 891800694129475616) (lf 1409359877)) (node (lf 12282290339) (lf 8043735262827291246616) (lf 12282290339) (lf 12282290339)) (node (lf 117661167575234) (lf 8486466146488078221370) (lf 117661167575234) (lf 117661167575234)) (node (lf 134155788124324) (lf 134703328591940) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 3288604689) (lf 837764092583575563) (lf 1071965575314260038) (lf 3288604689)) (node (lf 1369121227842879504) (lf 9150449846254446313516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990906280989720716) (lf 9371864833728054919240) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007267) (lf 7231916385199915925512) (lf 2007267) (lf 2007267))) (node (node (lf 18143619751945) (lf 954873077803057159) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 9150449850652492824628) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631495) (lf 8412724220483030745172) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105599) (lf 7453232280287582666764) (lf 2105599) (lf 2105599))) (node (node (lf 1827007) (lf 9150359763266782461976) (lf 1827007) (lf 1827007)) (node (lf 9445602264933595545776) (lf 8486403093894271664182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810637) (lf 1103464382010146836) (lf 1810637) (lf 1810637)) (node (lf 3326247) (lf 7231916392896497319958) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 7231979450987862016036) (lf 11074183301)) (node (lf 96768164659336) (lf 8412724187497681911832) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436416069) (lf 7822320312737077985344) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 5903624711100845686792) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12013756563) (lf 1116987273641295883) (lf 8781650087062056714310) (lf 12013756563)) (node (lf 12148170915) (lf 8486421102795223040044) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502292496) (lf 9150566955237920948296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 882780300735184904) (lf 8121147495) (lf 8121147495))) (node (node (lf 828746454143238280) (lf 1144026463994478603) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414164371814629402) (lf 7896161325630509187124) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510272585) (lf 8486511197877514797142) (lf 6510272585) (lf 6510272585)) (node (lf 3449251) (lf 7305766414088694906892) (lf 3449251) (lf 3449251))) (node (node (lf 15101075617) (lf 7084369463003828371480) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 9371900852629469298742) (lf 15235342531) (lf 15235342531)) (node (lf 17114603743) (lf 134700241584150) (lf 17114603743) (lf 17114603743)) (node (lf 3522869) (lf 6272613645666841002010) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490004101) (lf 3424633) (lf 855775195645329446) (lf 13490004101)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514207752328) (lf 8043735284817523802176) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973761226) (lf 6493947543058389352456) (lf 15973761226) (lf 15973761226))) (node (node (lf 12147957909) (lf 837769590141796363) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 8265123224305089069100) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 8486457149184428113996) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7231790286609372577804) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 1144031961552699403) (lf 14698373275) (lf 14698373275)) (node (lf 12953559221) (lf 8412724202890844700724) (lf 12953559221) (lf 12953559221)) (node (lf 12691900407449786155080) (lf 8486529217773582450784) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3211535) (lf 720657311219318804) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 8043618169236979400728) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 9371981917422762115126) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 134702523777060) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522881) (lf 765696606027989018) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 7453250305681208459296) (lf 548883)) (node (lf 99517413499013) (lf 8486403077401597247512) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 918817891967762443) (lf 7674755358550294872112) (lf 385035)) (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 12248998395249496195084) (lf 9150611986836148224064) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17181819088) (lf 7010510420318724866056) (lf 17181819088) (lf 17181819088))) (node (node (lf 12282159251) (lf 1144016568389681163) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 7379535397975390371892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 9150621000632472748108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884563640414) (lf 7010456379322219577356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990895282853200012) (lf 6641602569237720039448) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866551) (lf 7527136373262611120182) (lf 140200551866551) (lf 140200551866551)) (node (lf 999920078253801626) (lf 1103489669972656136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 7231862349700968775702) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 747687705076613156) (lf 2483134469)) (node (lf 126456052375714) (lf 9150539907251877609496) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200121538) (lf 8486484160886587736122) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029942616135) (lf 134703731245130) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 918828887084204043) (lf 7305793463174249873470) (lf 1543675923)) (node (lf 12953460909) (lf 7896107278036934131756) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 8412670170690432434248) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 882806691161735176) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 1026930672914726923) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526453) (lf 8265042163909842763828) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 8486529211176512684116) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018081) (lf 828755799320117260) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293657) (lf 7084360455804573614104) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 7896125297933001785398) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69825498701911) (lf 1103489670777962516) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 855785094336987158) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3285391) (lf 891802893152731172) (lf 188423)) (node (lf 1400875) (lf 8486529178191163850776) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 8486403099391829803072) (lf 4899512329) (lf 4899512329)) (node (lf 9076870067985174806694) (lf 5903633718300100444168) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29138736029715) (lf 864790088797028363) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 8043735273822407524396) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 9150593976835685220424) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 936823496263729160) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 1008922871206674443) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 9150539922645040398388) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839069209) (lf 9150611998930776129622) (lf 5839069209) (lf 5839069209)) (node (lf 3211529) (lf 7453376395475658784780) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 7896026202248525037592) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1103486372645683226) (lf 17114587351) (lf 17114587351)) (node (lf 3473719) (lf 8191075029336124031002) (lf 3473719) (lf 3473719)))) (node (node (node (lf 221195) (lf 3539321) (lf 7231916403891613597738) (lf 221195)) (node (lf 26941055082509) (lf 6863008545114027376684) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 9150539929242110165056) (lf 50033081294923) (lf 50033081294923)) (node (lf 827469) (lf 6051252706886319079432) (lf 827469) (lf 827469))) (node (node (lf 12147925125) (lf 954863182198259723) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 9371927868729675431980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 8265105227498765598796) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 12684894363) (lf 1035947767908483083) (lf 12684894363) (lf 12684894363)) (node (lf 1548469) (lf 8486529193584326639668) (lf 1548469) (lf 1548469)) (node (lf 12691900407449651839000) (lf 9371981940512506298464) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3326223) (lf 7453250299084138692628) (lf 3326223) (lf 3326223))) (node (node (lf 55528894275619) (lf 9150422813661565763608) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747322053) (lf 7822284280641524072506) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 134701181108260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227973) (lf 855785094605422618) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 7453277327278972731424) (lf 1335429)) (node (lf 8412526040113556504708) (lf 7896125281440327368728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 7896161328929044070458) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 16443179112) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961593105863934033926) (lf 1008889885857349643) (lf 999903583229689918) (lf 9961593105863934033926)) (node (lf 4228243499) (lf 9371783753541599313964) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 9372062987713613070400) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181573296) (lf 6494019600652427411464) (lf 17181573296) (lf 17181573296))) (node (node (lf 963870386017198226) (lf 981890277923356683) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 9150422829054728552500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054855) (lf 8412679184486756958292) (lf 6376054855) (lf 6376054855)) (node (lf 141304358953183) (lf 8781343810401557757964) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1319063) (lf 7379472332187444281368) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 8412580088802280210486) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 134699302060040) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 12416589991) (lf 8412679151501408124952) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 9150593969139103825978) (lf 57729259987013) (lf 57729259987013)) (node (lf 56631493189671) (lf 5460866824533992112136) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5570224147) (lf 963864884028997643) (lf 8191291221909447508030) (lf 5570224147)) (node (lf 1466419) (lf 8486403088396713525292) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 8043744296414825070664) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 101164197412872) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349911) (lf 963882476215304203) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 9371846808334429126708) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951382) (lf 9371981933915436531796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248821441) (lf 8191120057635816423436) (lf 17248821441) (lf 17248821441))) (node (node (lf 10625756967207516176400) (lf 7896017195049270280216) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5033746499) (lf 9150503894947532996662) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 1103472078725873686) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 7453376400973216923670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 882806693175001126) (lf 40133852274697)) (node (lf 10994520702000933650442) (lf 9371981900930087698456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 7896125303430559924288) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 828744803935240200) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981044251920580612) (lf 963869282075574283) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1482805) (lf 9150539918246993887276) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9371972920119112007752) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 5682263784414951669772) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 1117009263874179083) (lf 1269907) (lf 1269907)) (node (lf 855787295844221082) (lf 8486466143189543338036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510256153) (lf 9372062999808240975958) (lf 6510256153) (lf 6510256153)) (node (lf 3326217) (lf 8191264172823892541452) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 8486322012608304431128) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 1103478676466827296) (lf 6510338081) (lf 6510338081)) (node (lf 3440955) (lf 7453223280784909303834) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9887652990688889487364) (lf 3359103) (lf 936849888971980842) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 7822239236948668891180) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 8412679173491640680512) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291535) (lf 7231844327605877866504) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230218758660702340) (lf 1035927976698888203) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 9371954890327439704108) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 9371909871923351961676) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 6051207673089068548108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684845197) (lf 1026943867054456843) (lf 12684845197) (lf 12684845197)) (node (lf 69823350956091) (lf 9371981916323250487348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275530) (lf 9372063007504822370404) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 6272586621870053474326) (lf 3277077) (lf 3277077))) (node (node (lf 10773348923200854310916) (lf 7896071238244798824472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 8486367067296275890234) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8191264180520473935898) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p38763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac614c80af056146d602c81d504ee449c11347b780b20bfc8fd42b187420ac23c1c0ab00aa0d2c14c91fb0f0621e43aa805500f246d441c87b7243e097a914c4f70b3147c6344872f0e551e568f88794876b1c1c38783ae875b0ed438483aca44f16dc571522587d61354253478f90f21e3a8d7c025082543f621585408ee7011c87e422980b208a204fc773013d1d8602c82ff235d020e3b080828eff215c3bf41bb874206ea911c4d90d3d45d63fe87548edb027c8ba876ca44347cc0df521f800e01828d7d1af013d487609a81bc901721ec40551b180aa027c3b688790eaa0194003918c9003027c8d881068ee3027c3b6877110f221a43aa880100c6002420f521b88a6132a90cc4d70d3d485e03b92168f5b0bfc3d65217817a0bfc8e85215805a020a3bac09f0eea20e442c86848eef1ddc04f5213813e1db443c875500c9484602a8129020d483e2f08542a41b1d64409520b8eda027a8c6d18d0451218643e88610d55481e02a9206a41302a4034c05500d1481e0188060a40b01548d4520387420aca8cec5e109a11eb602a91b510721eb41138015000e46728dac0550eba1e2c8da51afa35e08aa8d0c7870f251d0e00d809f23421d0a3fbc8690fed48060f0828e900f1f9440347618ec2027a3b7c76f013d150e04f84d10a861db28ffc055014201fc03191fd8eb21d928fdc0bd0209096e1a5825aa3f316cc6b951f786fe0e8a8fac8830fbb21f43ee51f38f0e1e728f8c8570f6947be40b87e50ed51da63db88390ed147b643787eaa3d71b3437c5157910620ae43e882a8fb7455c3ed486f90e221ba8f4c775013d206643e8818a3cf048c17251e585860b928f1c3a322c345843ed51e189ae1a728efc6d70b6e1c6a8eec2c305c5476e15e83aea3b30b141c2834e90ff220443f917c8ef71dec43d8756a3af0b0c1a787db110221ac37c51cf8586473a8eac0590ee61eac04f867f04591ece12e809f23421eca3d8c8790f611ea643487a8a3a71e743acc8690eb1474602b809f2362042a8e7c2e322960d3a8e6c8810fb545e617187c1a2f21be23b1c7c10ec5472e3d987c18f820aba88ec043223945ee8bd86f8a39302bc3a051b790f61d8a3a9c75310fe1c6a3d3c07900b207648db825d0f4e471e43d87b2a35f46bc3d451c580b246da3b0c76d10f21d828e1c041008606623a6c807013e1d343bb51c18ee2027a8dfc09f08421dc48dec869100146ee3d68839100946e63a482aea36f07641144741813e1db43a087bf055d46d6030800502091f0643d87c0a36746c404f47c58f8a027a3c3c8690f0d46c63c391af90d21dc23e2c773223204123a4c7490f8946b643c8782a357015c01880a9025246a60309189813e46243aa51a790ae1e528d2c463081d46663fe87988f4b46643d251a390f21e923c8c87b0f211ff643c87fca34321ec3b7519f8f3206f23c4c78910ae1eaa8cec10500c2466e3c1919990f21d528cbc79b232b21ec3bd519388ce14ea8c8c2bd076d463e3a487aca31b1eb404f87490ee9462e156809f0f7e462643c876ca1cf1b3487351878e5e1a2c39347d98d8e0fdc2d5850e8ea31d443ec51858d8e03542d68510a297452c3ed518383d207ac3605181857a1cf434f517f822a0c728bec6cd0e3544f689e87daa2f70b948bcc86d0f9321f43e451718d9245c23a7c86f0e9e1fac1d1517785520e8a8bac741101e13328b9c3770e2145c616582f6a2df1cd48b6c6e7227545ae06a82e4865f1b9c3618739065e1bfa37ec6c30e6a1bf28b4c6f322cf1b0c39a86faa2cb1aa4172516383c600a28b0c7530fcd456636184ef22b1457e2708580a2bb1b6438d515b836e0e928acc0fb0a21455e3a987e7074945563f387d191021f428a9c6c3068a1bfa8a8c0f10329453e36384ef0b5a03c428847cb8f960e943a787eaa29b21fc8a5c8810f8d45262d68710a28f0b0417251458b421c428a1c1030609218e43186aa903721c440d51418dc21c9a89fc831107e1f82414c881105144f6440886aa2771b0c37d51398e9e1f54182513790e21f2a878c6af21e144d61b98710a267168423f84a68c531b1431451318db20e0c181512f803a0094206512d83c20a0c134512b871a0d7a2f7c4b30bdd44a61e584828e071cdc3815121a2423b5c2248ed0a24f0abc3d288790f7d44961b583628e03445c380512386e21c42890c45b08863b4a88fc4310dde10ba88ec14300e5446e401911990ae1e220f2c369059a0bd20f1c1e303ca1b0288bc6e10dca176288ac6fb0dc61b9421b51138d6a1aec29f45ef80120004222841f0bde1332888c7390e05443e3718700a21b35e43758d508bcb16d42f2510b8b4e12ba884c6c30e05441e36186e10dfd17be3fe854390f2203a29ec5430d6e14f22f6c5ef0bda1c422f4c5e90bce1c42882c53f0a7a1bbc88150fb878a43ea881c46322030f0c21850ff88ce10c287ec46900e543ee24c8482a1f3119c21750f78b5e43d61bc8710a1e71ac4878c37321df16bc38850ed83ce09a2421c87d108543ae2d38710a1d3192c86d40d1818e03440ca50e78df21c6443590e5910221fa871c6b70d621cdc19a86fea1c313cc27a8028a1bf1a9417150dd858a0df41a650db83ce08da86cd0d90aa2155462950d998a2159c63e50d7a1ae2ea42b38bd2a1af15442aa8baaa1ab320c648854f18b1) (ReplayFast.packedGroup 6 0x264c03b807906a647641a882c311fe0dec1bf88e9124e0c8c1bb873f039e0ec2974c37b06bd4b86970855d12b94b9e2d0847f0b254b962d192dea5c71bcc08a853ea5c303c42b588a4a5bf05a42ca52dd8c0e4b6e1fe8628a5b3182c01452d78e121a5a96ac5ad0a1d160e2da8582a58301dc03d84dd09e24b02969c07108e5464639e9190a5a31cf43884da98e5e36a2967c0f90a294ad6305860900514abe36287109b5336a44c085cf1b52260495785a512ba1a2439286eb0dc225ac2a58990a55f1a2495788330fc61c9439586ad06f64ad438852cb86d61c42960c58512ed4abe6d4898125824abc35b86890e494ace8f683a4a55f36a44c092af25824acc4bb92cb0b294b3626b85f0a597069c8f852c9836617da962d2c50e214b1e07d82f8a58b0dcc1b692b5124e0df448952c381e21442960c07700f616c42e385cb12ee25ac2728586a57b0ff428752b39b522604957807700f64a9c2c1858512ba16c426e84e512d61bac29d85f12206143a957c07700f616742d292c09b5336a495787e1106201dc03d85ad0b464b02957d2bd131236a4957807700f216bc4a4867b119a181c34487270ce20dec13292b2a58325dc953895ca57f0dec1d252bd9b5219dc2d789489b5336a4489836d0e221abc36289890cf2233434492bb84ca19c26d4d2af00ee01ec03a80792576262433b867912922334344837901161c9439387111b5216c41bd847f06a225dc3f088310b054aee95d895d00ee01ec03c86c50e220ddc1bc88e9119a0b0c33d835312921f843038689106219bc953847f12ed4aee363871106f20db4466867b0cf225244c484030c0e1a24316912d0ce14ae6303862aa56f09941ae52b580ee01e41b692b386a2244a958c2c306a50ebe15b83aea55f1bac4b586e10aa22642956c36d2557168c38852a981f61442953c4e10b09201602c8805237a463c8e0801104514a9603d84bd10114a8e2d08598a54346dc3ff4f45815a02840558f44a53f00cc055845900c94a76306866ea53716a40cd45f9a2ea018a2f9c5f90e0e17ca934c07f24d206f294cc2ff02094a5e1e18537085d46e68dc878a8313062438852958a46042a3dec6150f794a4e30a8674a5231a2434b528f879e0f34360528d86ee0bd2945c44d0c76019c3d2c7a504511ede17f87b70f12089a944c18b031249da943c4ef0a1d4a16424882d0afd4a0e16582f4a50300b4229849324ff018c93ed1fd010149ee3038628a4f31a2433952778d2a1c4293ac5ab0e2149ce27787d8a4e3178c265526f8776107a936c7e50f5d49ae0de808124d346dc3cd5267a3761042932c2970c721a0a931c537086949863038674a4bf1df43b2525d8f1e056a8eac7590efa1e1c8ea8062a4b70b0c1a65259a3ba452c1a652578926020292ac5ab0a213d5e7ab863b1ec1494e17187c90fd20e8a928c5e30379493e08391190e8d4936013840ea49711742f1806924931d6c923c79f037949162308068a4871b0c38852418e121a7a8f9c5df0a4606f48f98106a47f0a5c31c9127a24e08a291ed1ad0ef148e60589238a477141c06f52398bc648de404919ea46b041c8d0815aa46719d43038615043d48c61e18436a45f078c10f522d8eb2019290dc6c90d860d1a90bc6eb0e4948561b1839ca417135434f50d5852a4352355c7510d55480e251808ca3ff0f0c20851d7a3721d728eac0df0a92041a8e5c7ef074946ee1e483c70d8146d6030919b2455441e3969106a33b0c0c8c6c7d10f8d445605590d9852a09b40eb90d5a3960972440c73522111d8e01680a50ec521f6052829723691d8e3b1807e863f04a49154317862e1ae418f487ba3761082041c075010521e602c918c90e31b4c8eb4869854a475212dc07904b5219e056921a90cb12d48ce48638532480a42fc2a3242d217603a91fe8bdf02cc2f7485b8d864452380c6c30e01216686c90d490af01d490a47a7853a1e9a032c05500c9018602a806080cf0154033406380aa018a0acc07702b1089e02c822684bb01e412e415b80ee056a211c05b0845108602d842080ff01d403f447b80f611ea20fc05b083d109602d8424845b0164116422b80b208aa085c0570215041e02b81068213015c084447980f611e2040c0750101097e03c825e82bb01dc0ae46fb8d861bea424c87110c520fe43888488fab21c43ea47bb90fa1eea301c8690c051d1643487448f4721a43d1477d90d21df2404c87924151fc643c88088fdf1fc43f747e38fe21f8a3e7c7f10f9d20f641f883c906320fc418481d907e2072425c85d1095203642e880c8e9722043a54845910221123f2c7e510b5214e3f2885290771f9441d48278fca209a40bc7e5102d1fee3f287fa907320e442c48519072214241bc857106d209642b88248f3f215c3cf47f590f61fd2355c8670d55210643286aa8e97217c35546039082180a00dc74b00351d1e3a3801a8e8b1d1400d522b817a041602b8104a43f1b8c89d51598b5a4562381c6c30e05443e361910ea2231b0c888462b8d8a18aa17cc6c905f1144636385108c5f1b14317462d8d8a18b228bc6c70a2d144e36385128a1f1b1c28745158d8e145217bc6c905ed0bee36482fa85eb1b2417a46ff8d861bfa8fdc6e322cd079636481e48f9b0f2c21747bd8c2600a20c9c7cd10ba1ef20c8c1930e1e064237dc6e50df5)) (q (ReplayFast.packedGroup 6 0xf943fa8756a147111c22990a2a5434a84040532f868a2202929c2c124a5434e370932ea19f04ac72f5075845a1e240855071a19e41cc838863720e9433e86990cd0c72433a869c63b0c82434a9f5c38322ba4fa61d193e78fde2222888c37922214f962d1816903294f8e0f982a9049d43be1bb90eea7c3181432953df8eb6200c223841f0012018a9eec66b0cda19329edc29710f14f668aa83a4a7af0eec21e841ea7ab07549e9c2a504514f4696a80fea45b132c9168812a79f010403953cd8042009c8708512a797183432653c9893e4f1e1e28482a78b02e40ad53c38dda1c9a9e0c36d21dd4efe05e810aa77b015c8f453bb89f24ee61e986c0a76f02f40919234a71b1cc49b7819f27194ed60e293a2a7670d9c38853b18d161ba439253af89de4eb637986c0a7571cfc89153a9886e11ba9d3c4f3081d4e96379853ea74716a42fb4327864e4c7a9d0c47f09594e7e3028628924f18ac3148053124d4e76379853aa7370b4407582f8a73300a487080e90a214e5e2da857ea72b0de4045828ea7270fbc2008028a35f00748d7539187060e923d2c7a500c94e3e0388254a30f1ba48c3538d89de172c375853ea71707441db484189a617ea40ec81d10814e062d6837327014e262d784aaa70f19f438c53858d0e1a629c1c2130c554e0636392d0a1fb1bbc87e537f870a439a9bec27304da3d0a9bdc86d0f924772793cf2704de410a8a1c6df22854de63638710903f1f3c40f537789e216629bac73526d14dc618293710df14dce89c8884a6e31d4443b536f8b9617d29b6c5b50b0147f6016806323fa215a9b5c6d3058a0b948c68304a6d31b9437f5367909222124c8c37113214d9638783b6a6c71a2434e5361809a02329afc1ed03de1b029aec37901194d6e05e8800a6b301ec25d8808a6af0a8c8e04e41814a02bc72053558a660f3421b5353815602b48245351825a04229a7c28101194d3636a8718a69709f49a4c1e104d14d1e0228072a68b1cec34c53438cf22c1a43fc87f10d54b7e27b92dea68316a4954c4ef25514cfe86d824ea67b122c2438eee8bf317e420f533b825a3b7299cd1570b013f16413875e86133f0c7e286391f3d0c0618086a506114cde2be84788f731f943dc5335809e03fa999c64b046d4cc639b8710a65f1cb489d523b807a48ea0c4c18b03111dfe3bf80de8ef7115c283877b00c54cb605b80bd1dbd1dee3bd80de9003015c40051a182b24684083532b80a600a2994c7310e494c9e37293258e6e44ea991c29503ae09b412e5321898218dc21051b3a366042298fc2cb06ee0bda98dc35b04d14c6637383290dfd4b1689b87eaa22316bc045819a9b5320f444349938b5217d24c8c2b7076d26261a09110930303bc17b497784160bd24b5c0f506720bda39cc7390e2125762d287109293169428748ff8dce1bf2406c4f70b29161e303834387f218a2191c343130216a419189910e6e20344bb86c31b52264c03b807b0df644ec4b586e709ca16f447f858710661f8c9624343864626441a1895d0e6a0c8c4c886fb0a8e25aa1a1c5ad068625244c4434386860ff498ac50f24871aec31449498cf24c7a466c4f10fb12036406837906da233433c867b1312252423f92b9127344b4930480d8b464c521a1c32313221cd41a14497879610c21a1c9390686125c2d6895c86870d0c49c9243101a257428786b72631490e191924313214c66191913b13210d0e98c895d0686143498d931f919a0c8c4c886c321ea0c8c39a8990a63b022c1495319a636233498c8938a63724e498f931b08064c7298fc9490cf619dc4668989082b083c95c440b8816008420a531986f24c6298ec67913110d0e49c8343263725744069319892e4c56191899125d71b0c960c7350e21438e026849f124f0f1420648a583e64ae2417d13b0d6a18aa406c7090646264489d86e50a9225aa24bc55b0b5226021a1cda9132601dc03d8075262e25dc1a185ab0b4a25244c084c90b0620bc40684970cee0f5c93d898886874c5c4bb8da91326144427792c112d620c42de88871b52264c36b86b7064626442a785571302229439b90e30dfe23fc1a1892707061c6a191c323262a25749758511263613bc49c855512d54bae98a895d25d626242d59318a6370c8c98a895d25d6262428b83f7263319dc4a453178b3e13c42885315a5d6262433b89490aba15942b08981114a24e42d39313839a4bea988c5bd0b0d4c3e2788514a61b0dfc1a8530b8d8a4bba982c16903314bae982893925d6159c4c053098de60c6a983c73d057a1a62982d2eb13020c8c2ae855112ba25ac981c3fd25ff13bc28952eba5d616a497d92eb0b524bfa980c73f0be14bfe39d84d925fb068c2f852fb8e7613642fd52f385820e0c18252eb92720c8c2b0855512ba25ac970c5a5122713bc28848e98b6245f240dc4030c590c8e06a92e113024bac4bb92f311d2206c489832325f31f7c89b91e4903716a41b6881b12ba1b1c977481b9b52264c366807700f64a9c270882d226e21bc40d82e90df214240f9862107ae18bc4c452f789ae17ea97ac6f3022a0c6a979c0fb01de25742b288a4a5e3099489252eba5d613c427b895d0a9625aa977c73b0e214bae97089810b3a17242ca859325d62624362873b02fa1c42975c67725d54bb6303866ea5d711fc4a443239b52) (q (ReplayFast.packedGroup 6 0x567e2de85b51aa156762d58087080a12baacdc6c70b564ecaaccd14f1985565e2d584032629565616993aeab27116c22a8449218956462de8d4cab1f1af41ae558d8aaa3532ac5c83f0c8556262cf84f10a1e4c5cac3c3c52b0b0144207558381aa451aac0c60b040a18aaabfc4f10b3e143aabec6ef0d8155ee029804f0a294ba68be815525d155e636182d30dce1b023a7c74f0df155de33e82a90d3955d61698364aae70e0c92954f5a9ea14eaaa4c2a92a9155c615c9222aadf014c208556d8b5e4ecaab5c4d527e955a615c9394aacf15745f055658d5a1abc32655638a563bdaab0c5b70e2d2116422886aa57f06cc95f555f85821b743a5555d8aba2dc296cc62f0c56101c96c517786f645daaadcc732ab319e4552555785521a7aa9fc67d2a7d5556a9d82790745554e2fe955183e618aaaa7c6e522cd55361b692eaaa97135c2fb554983660e9aaa3c4d50d2d55163708724aa8754f456f55418cfa1a5aa93c6cf2a4d54fe154869aaa7b07eca9dc2c105c552262d1836d29114ee61e893b8aa731cd434b5537a81e194411c869aaa6b152c2ae8d4caa6707ec174552b858254aaa98c4c30e8154be15c828aaa5b0aa4145551f8572547aa6bc38329ad54ae0f982e2aa5313fc0b88594aa4f196437c5165a2ca1422a92c2b90d3d548e377864caa4311ac0238470a397472c444551f841e0a2aa59c3c52965547636686d917c9546e0ce81a106c1546636686d51af5545e870850eaa2b067c29e55138dde195aa5cc37129715446870850f0a220f14a87c0e90051540e2d59502aa1b542c669856d149d542e2b3856b142954262db8d44aa0f16ac20292ceaa0b05cc2fa54a38e5a528aa81c4030a1d540606a91e4a9ff055495854fd804a008407f54fb82aa065aa7cc6a90b0953de0d983a4a6631b0c99854f58d761932a79c4f9005153c60d98196a9df0ae414954ed8db20e0c38c54eb81aa05540cc54e989ae539e39d8696a9cb20c44438716a99f135c39d94cea297452c92d52cd8b4e1cec96654e386fe47ac89e925aa27f44fc95343d387a60f1431454e183de078431554b5a96a2212a6fc4fb0051537608a853ca9b7453438c54d987f24e7aa6bc7cb228d5356372853aa9a71b8c32654d18b6a16dc68d549f8abe527aa67c2b90d3953362a885671961532e2709396a99300a416d94c789f61b02a62c5b510fd530e2da93eaa98302cc3b654bfa26e20b239cc6c30e7152f6958914b23b952ee1bf8c42a9730adc14954b780a612baa5ac86f23d546ce02b91b2a967083c31654b186fe473aa57c20f0c5d52b62ad855d19b952ae107862aa953156c2a38c50a94f1a4c32754a580e2052aa51c6e10e5152862ad855d0a8e331aa4fc55b0a8e2842a4ec5511459526e1c291d9293347d438c54978aba151c5b054958ab6157459e53df8aba157c4e4522d815a48b2934c0a324d1492e056924aa6fb02b49ef4f27a6fa3c9aa49c4f725c54d5e02c9356a43b02a490e47b785461edaa1bc0b9286d50b602c942ca843112ca1053a18b424e829d7c6c7275d264e0e68992a4af029c92b536f8e624dba8d0c0bd23414c462729310a4471cec9115281814e4a0212dc29f04b55246058886490c702bc431485d805a2172380c7030e0151a6258946893030ddc4c0543d806a50f29fac5af27e9264639e89909c8302ac720496b86de25aaa47c38322b94b7e2d192de90af028442b512b86ce44aaa3fc73328fd523639b9368864f03bc19353b18e5e4ec28a0c72d2281522ea428910a91305a4a43c5950d7e0d8aa42c07700f24ac2a41c2d30631520635b913aa8ff0e449e147718ee2000c00985f8a8fb1044a04840ea8f704a4a0554798d7e0c72a3bd19b00c551d6166836906bd0ac613682b0a82f16942885121a242112ca0b547383aa0a8c113547189e21652a37c6c1237651b63088028a8d70f0c2175469877a121c23c54678c2611f433754658b520de4977546380420f149dd82cb27a151860ef8236a8bf0994145545d83960dcc39983b08a870a640598542a8b715342a985591a6551662ff94158cb2505437c53d38c824f4aa2bc5af033551562d58514899f06f43d08817099d514e3438650a8a30d54896544f815e2002a26c5db0379512e405847aa89314ac0835447893243eca22d3170819510e122862aa8831164714543f852e027aa1ec0a3010150ee3798320a87316b44895437806a037aa1ac77d0f2550ce2478080a8631adc288525f806a028c92f542f8d761452768ced108a23b4aa08d4111d9e10ec76b542d80ea0a5c0528776a8231114a08542b8e7617daa14c5c310761e32a13c1d5044d509635f86b90a89508e225845d2151508622b8461218d507e0ec8878a38b0a748e2487f90fe47aa75cceb908863aeaa0ec26f04ee3a1aa0dc16905a60d7aa0cd249240d505e22e8461219550563a5886aa827200c8de91192382003c0835411887e3b32a07c6050c55503635d86b50a8143be36490eea8170a8c3d653b38e7a4eca32ac7c905d1194632a86b50ca150262d58912a80f00b48d4540588824292a01d27704a550063978710a7ff1cbc95753fd8d9a1c5a9fdc47f0cdd4fe617f82a323654fde39e9134a7eb022c25753db83aa4f6a9f9c37f22f94fc63e482e2a4bf020492f80dea7df428c75c53e586da4f929f6c03300c6) (ReplayFast.packedGroup 6 0x5c4e16b8028ae235c44507856b19695c462b2855d142558a638b871d0daa311c1bf8c9aa49704d4925561998020e145d14d498b6e3522a68d4d12c3157aeaf594cd2c5234cab87c37f0e3647d41a856cf8bb2058c0e08194ad875b0cb67570d82be03840e08190ae171bcc27d82d70d812e2e38c8b8b0e2d4e662d69398adfb16a497756fb8b6252d2af4d6fd2df657a2a1dc1af0bb206b4a1d57098222052a5c5d4ed06fe2e342da8b8aae0f07040d8517f8de645fab82c08b27115c0e07782faae031afc18c549986fe52641a84b8986fe0e0c5c455e5abca2f32b7fc55d170d576eaed8c5918ee156c64855dbabb615842ae8c52adfb33946a0855b1af15bee2b0855d19b15be60e685f2adef1b545f656f586fe0d32b79c37d13f1586668e85bd1a4d28ee51d8a470b7a28f2a4fd49f2c315bc652685b314891dc602d8770addf1bd436056ed97ee0e145cc56eb87060dfc5c956e986fe0d348fa871cadcf322c2da8c90adcb1f5444256e38b524cc2b70c0c5018e1b02b6fc5af09595b762d18592adb747741bf914aadb30b0c1608b8ca6f74dec8f54ff3a1220d2c7f954b389fe16525bfc6f923d62dfaa43c37904ca52cc0b485a3290e5b560d78360a9675b54a5956d787064db2b6ac26506f2022c1078290ada713942c254b5a96a4ff2a59c2650c0e19d4a598482ada329342b18cd0ad9f5b3c63b56c3ad86152cb61856513fd5b0e636855913f95b06b6196c10ac6153466356cf9906153450456cd937a15b459956cbad9615842b2899ead972ad42b689a2ad9315842b68a2cad8f5b1c2a5856513495b1e56a85591345346e68d85610a9632fa68dcd1b0aaa32cab62c6ef0c9d5b0e6918a370aae32eab60ca190a92290ab5fc42708e15af656f8aeb0a9a26bab5dc5412d7306b429d56b782d21662b5ac6b70a1d5ace0e285faad630f0c21956af84a64d1c12656ad8b62523ab55c6f10c9d5aa61c183a2a77713e49dd83d4ad4f138426f8c7aad2f0f7cb4b45cb8b964ec2b52c36d26615a8e44294ecad43171496f569fa7ce1c628e5c383239653b2b4ec6e326494ce636b85bd09ca4ce438b569b86da0e64b4cc16106bd5a5e1ee8cacad2b19e457a56938b5a1442b48ca4f2d1f15646a6568b8aa25a2ab46c56b14655a2e2b58a3ead1354d4b43c5511a3d2b2633b8ac8ad0b19dc5a256838cee2b4ab40c08d032d59fe27995b4acfb1bbc360946d8c1e51b2b02c6112c0959ee2a58d52acf316f497456778ab22952b3ac6ef28dd59ce1b6967183965982b37c8170f4159b627092e990da21ac41590e525d21602b35c32b23b559a626a9180a3b71cf48ed56678aa2157456a566584060844014566385821b644245661867e4642b2fc42b08d5580e3799602a6db16d49b6915722b959768f784caacb701c42375659835e4ec2b2bc21105f159562b2854b1479594e36c86df1aa5207e40f8508aca34634172564f86f6592ab26c09f106e170ab25c6d709ca16f499c871aa62316f49889157291d59262de8cf6ac8f2f741c18d64a8af021ca2b56458582036c172564382aa0652b20c5ad250d58fe19e86fcac7b0d1437e52278b6a489ab1dd48f2c734534a9d4a3b8b6a16dc51d5637a2b658d696282e4ac670fdcad453778b5a05a49bb5631867a441ab17d28f086d58b60ca81972c57012407f5619ac3232c42a98a0eac37586c660854d142558a62b48cbaac4f158c59b5625836e269a066c0cd023d588e27c842707a9588619d8980ac3f13e4360561da32a1ffab0dc5490ac628f2b0cc54f0ad228b210ec0f7043a0be2b0bd5f72c2b01340cc56138b464baab08d3930c51583e36a8cc4ac1b1adc2cc560b81b60ba2b04c5af25d5581e2158470ac0b08c43295603866245fa316c6050c5958062159522abff0b0418255fd8de210ac32955fb867e054aaddc6eb2b75517619f945cabf3036c50c55f7811a0662afac01f004e1032298c5310d814db6270936cabe7085431755f18ba24b7aaf7c36d0b5e4ffaaf5d5eb299957b62ae85610aca284aaf5c55f0ac6335aaf4cd350ace32f2af3cd350ad628e2af2cbe50ab62ec2af1c2c10da60c0aaf0c19f2209576eaed8c7096ff1b3c5bf5495a92a2cf45b9855b16ad5256af094950ace2ccaaf0cb370ac22d42aedc567189d57665e38561175553365298a190ab628daa50d5db29425334aec55dfab820d72aedd5e12bbe576aaf0cd1d1a66155465a55df8a96158466055dd885e1942aedccd70a923542aeccd230a9e32eaaebc6cd0da61b3c5f755d58ace26e2ae9c56d166d55362a88b3496db2db44dc855316692db62b4854f137d2d8e2d6954c96b32d645b685b316c52d662db85b516b15746ae889c30ab22d6aae8c56b0aa226faae7c36d06be57360d08194ab9757041af55c9935e154c57555c78ad615442b38a10ab8b57142ac856d1981571650985551479570eae190bf0bc640a2ae1c5df0bba409aae0c2d905b600a2adfc6d10da62f4aadec0df232e06f2addc733071a1ca2ad4c5ad2b5156e637882330c0a193a8b5c4dd0d5245aa9f4d3e90e3156de2de93fcab6b10bc32955b38d8a4f02ad8d4ed07064fa2ad7c3fd273d45ae8b58514ab5b0b4c1cb835cab5709e4a9d55458e5a5512ad4c0f10a2d569e0aa9310ab4b100c31455a383f62bcaa84c5b52a11568637886110d81)))) (q (q (ReplayFast.packedGroup 6 0x43c2a058498b624faac22d845159d611e307842d0ca5611632c97bd1599610e35f9620b0831364239583f81ea144ac1ec0fb263d4d9e9b3871ab0771afc35c853eb07303ec98b5837ad8e60d64d4855d134560ce56f8afd0abe26bab63c56b0aca2b62b5ed6c72d7920d62e1815b0f2220d2ba6c6292e421264ba658318c1a193ac17c70f0a2160b62408592ab17562c442582b86e20aec39e83b2b053014cba558278e121c1c078914f2d9d39c605580b31ce1609636c918cb04715f47f153738db24dcc8ae5821877a00fc3a3401b900e006ac0fc5350a5e4d7a909c0552425607601780b90152056cbd08062b037148cba453d7897e4f5ac0cc4b30a4a4f5ac0bc4b9077e107ac0ac463252d49fe22b848f24fd07be13481ef0cdd604e2ef921c8ef700bc3bd58118a0e0f8ac07c6070ce160363448698afe35fc43f4580b8d1219c2c04c59f28e1601e399980586e6600e3639148b003183495d57ff8dae4dcc8ef57fd8d7e0d7abfdd14d23c95fe69f39732afef05a4bfac36d06bd21ee26081d510f55fce23a866eafe31f74bf751358b4644d2bf7c2c3069d5fb60aa91d8afd716ac28757e98e7a0aec34f57e7800a041abf2c5b52cd95f8e09281231d095f86161874aafbf167c38857dd858a0df418157db8e7a0aec34c52b786d64adabecd2bb04ca563abebc7090d220a4a9bec4b326f95dee0919748aeb3168cbac56df81165b7ab81c3772e0508761bb821cae9f1cd4905545f86d6517a4c9c737132552ce2ce977aa8c7168ca59541986d25d3a9c6c5a527190f461e89462a3ab049c8ea53f980b24fe23e2c0570f89504e0549418a7a7015ca09487b8c8221ec9e957d588a600cc03145f982524df422391192422005c00285f8a6b701dc9ad57d3808a458abe8c5a50bf55f3e1bc96e2af9b010c039497786ea25dab2cd659230d5f2e314958127255f261ba8710af8f014420645f78b9e17dabe2c0f5282d5f0e06a9416a5674acc37c5635ac6a5cca9c1c60527055f060388115029d5efe2da915c8caf19c48768656ae6b5cd4bdec377042618ac35e821d2e3d5cd689797352f6b0de4045820f29dd5cd689785af2e6a135c39d96b2ae6b44bcbdb85af2b025cd420197ad0c521aeca878514ae6b49ec3039734af67046c2188540af5f5254aed95e92c765762bb3c31b04760c82b9ac62b03e6560489797b72f5e5eccbda83f300521b14bb3972f092e5284af495eb0d9a5cd4bddd7132e455ee61259120af6b44bc30395a52f695ede20395f2af6b44bcbd795810c0e18a431584072e5e438cb86974aaf6716bcbd8c6c527ed5ebe89786070c520fcc20384030b5e181c1b695810d8a5e14ae0802902ca573c06096e1294206bc88f853ca25f105489757ad8c120fd431457ab86e6073c8c84409881257cabd4c60b040a08bc16a81f0af4f0c5c11c862b0d7a1ad418d57a5845e07c2961c5ad258544be89797a38c0e18a431583f5081208149cc512fa25e5d32516ca2d0ada32c2bd0c7910ead5e7e2b2856114215e761b981cf25355e6e2708508af3316c42fa579786fe2732bcac6f3022a1502b9ad4952bb657a4aec963b231a16c40809734af2706a42cc578f8de2194a897c6070c5218ac10a8205225e0fd49cc56eb870658ec16085df0f9544be303862b042a023436286070c5218ac10a912f06da5bacbc78d6302c257dab05c7c92c155e3e1b681c102c2065ab75d777081a0f0c89796eb1ac605840c881a3033e5cd2b75d77703825e3c38396eb048e5284bc8c11302a15e3e3839777048a5baaaecd5d92bc95e3615e96eaaf17182c104862aaf13066c0cb80c32669358e02880fe9a93567c6a48d62ae6f5cdc64f578783420642bc2c02902ca572a1eac4f907a95e0e169917eac3f1bccb0f578181e207342fa81a90321536e1bf94db23b95dfe2b58ceaaefb1714bbd81770be95dee2e2880cab93572457e5779a32e037abbbc36d2df95dd60789316aee710746af577184ae05541a8576f84da0e8abb6c6870ce15dae352871aaed309b492d54c78dde531abb3c607281e1a1cb9786712ecb43b4bab57638e12066abb0c1a9035e0d7abafc7090d315d761c1837f14ed5d6e1bf834ea75b5c4c9d6575986ee039c0b38198aeaf1944b6287cca967059ca5953ad89ee4eb2aeed6c52bb95d56303940f0d0e4d2c338574dae9a4ae2ba9c0530c515d46585867b1a31495e01c9256ae9f0b3417b574d8c0e249cb97574b878a00a2b93d7271812158461157278aba5c9aba4c0b7020d5d1e303867507a6120aba2c55d13d55d0e1e88482ae830c740d58318abb357642b397288f971f2c17156f78e364574b7b457b8fba21842bd834eae7f135c04656b98d6a5ae4a06573d823a0c72b9dc15f032a067c06957398db24bcab9bcc4b06fa2fc2b9ac53d29415cce1bf83a4ae6345348ee572f8c0e19d40f09720ae5b0b2c9d6518daa764634979572b82c61652b94cba7175615745d856eb89b61a7ab0cc161072a070408881b0ab8f1bc4b8986c0a1175bacb0c507b86fe2e0a825d07b209609b484555c5ab8e5712b93c56718095c9663b837f184d5c8e37994c6ae4309a433a571f8c561af4304860b05f25c760738028ae372aec2ae8ab485a30b3c1688028ae270b54b895203809a480ab8ccac115fa156c56f5717835a0542b8ac4f72db9) (q (ReplayFast.packedGroup 6 0x66ac6ac6c50d8e1584c6a406b8d8a1b0c36398d70892116c230845531b201acaf584d70816365c9e798d101aa1c3494d406bb17201aac6cc6c50d8e38ac6cd8e312bcb011c8ff406b81aa1ab436186c70d6262f403598d931b6637cc6e853f029a372419882432bca37fc17f81af1c45637e0a48e16b1bb050470b58db8d8a1b1c8ff58d98d5a1ac42a081411c3162e606a870b0e0a62e2c6bc0d50d861b1c3648cbb167a036cc598a18b17f19dc65658b3b17e0704c5958d58ada197c51958d38d861b244e48563167962ee65198bb31a21ab435896bb01aa1c2c359870d0d8e1b24c6985370352034cb1658d3b1a21ab4358870b0e1a1b1c364853f034a0464b1658d18d5a1ac40d1819f0a7d633e3858705319b17342fa568d8d8a5a3497e85650aba631c32c8a4ead1b1b1436392fd31961964b468d2eb19734c42b58a34b19327240fd8a58b18f15742b28a50af8b1ab435897c4b18b19dc68b58c38cee342aafdc1cb2bf55f0619897c0b1830e0c9b958bd8d5a1ac408998bd0a7d62ee65198bb317f1ab435881130a7d62eec5d807101aa14dcc5ec1a3029562ee35886ad2d75328e06a86c30d8e1b246518b611a46036c52198bb00e20704c5b58bb8d861c2c38286c7294262e60e685f5316706a4c444ca38e161b1438286c30d8e62cc2b0856531722844a508cc3039a17ec26b8677194562e6c5985650aba62e40e092fd147962e62ae80d50e164becb2a8071316f62240d2814ab1671b1438286c71a3e197c32c8cb11a4262ccc5ac6870d2d62ce36386c51a3e135433b8ce6a5fb1c2c38284d925fa4beac58c565147d5bc651d96f114a962be37883209f7341a47dc82ff214162b6306868d0ce154b61be90dd0746095ca9658ab88ea4a728a4c6c706f2452292cc2c324b162a6b708028aa471834215868d2a45629e1309124a49b007c92657bbaf7600a2c52c6eb0bae1ca2c51c24d049e01c41a358a18dd21a34327589f89ee5d0a731c0551cc53a0e05580af01663a0a731c05700b6398a810c0ad01524082175c36d06c60bac16d80feb13b13bcbca57df8d8e5f7ac4dc5b527f956f605b95bcaa2f16b4a8b589980820232c4bc04b0119625697085a5312701442875891870a0b141a6576d8c1a5db2c47c7c3055d623624d804901194a0e1929282b1171a1c94e58898e1a1c2c0ca5847854608aab80c6b72e013fbe03c80771fdd58163779605308e00a2c43cc9d17fe0e145d058858a4a5deac41c0a100c9620686e837d23c561fe1958233049961f62d58516b0f74f9c9c8587986824422867c135219d61de09a812b1cb961d609a812b1cb161ce05e8106b0e302f40ad586f86e6065ac36c5a50be961ae1e4840eb0d34d7c134586788c651aac32c02d00c5395609a812b1ca9488600e9220b0c70b141a758618e92218ac2fc05300520fd4b28585d80f201dc7895221804a103a16ec027004a0b748dd4105a44204123b5c7fb0ed5616e39b85faa4a302c492853d5833e065243cc04301fd20166b78d370aba35ea330c3cb086d108631c93d50f5e214c3304019900a1084009801910f154c614a9530a4e3110c938585980ae0164183585786e20adc14558558ee61a7a3a2c7870e8a139cba4585388fe4a8ac27c59d0b8e1652c22c13b3087030408f5675822a0542a37c0ab23ae01929c1c5ad0a2d44be0e78346959f072c1b99660959b2b34563946f15a2152c5628551159616942ac89a10aaa4c4c5594acda8de2b4489786b50dde2b3c32c865d159a2acc31497cb0c560ff4562855d0aca2b2c4d0922300e2043c12281c702a144beb3a938328de2b44559865f225e2b32b3ad46f15a259d45678659159a6114c278acb30864c0cc28c55d1589613e038958130824e4c27d810f3097173429f5843b08a610c213946f15a259d45678659159a5604c2595f301c200a2c25d46f15a259d45678659159a1b14ac0984b27256116a378ad12cea2b3c32c8acd134261142b28ac4b097181cb705845a8de2b4427783fd129215ac5655843a8de2b44b3a8acf0cb22b34ac0938330862684c228ac509de0ff420485410a2603049e85845a8de1594568584380e211bc9c984fb309559d63069674b05f06b42a0567588561a1c326565180a6087aa37d46f158e4c9c5658881270629a41a283330682268453e8aa30582434c56983832c6e035406d9439158951be440946f158a0d142a689a0a8df22049c18a6928de2b2c39b913b21a61adc36586e715a6505c53e80d505820d141a089a11546040cb2892f2a8df22049c18a6921a62b4c8b78a7d05820d141a089a11546040c1c197fea7074e0c568873527062b4419e9108a70761149c18acd0cbe2acca37820304221a1c364982f134201c419d984315961544563842b2a4611bca0686bb0d7a043cb3a40e385a200a407182f6b0871364c2092d708e20f0c16880290826039417b582f8ad62b2ca73c4d929cd51bea37982f0d6e1bbc56385590a962684c1f8ac4b05f51bcc1798431342156456384ef2f89610ec21983eb09b0da417c57c588565aeaa37d7c50d761af435a946f305f6134562546f8d920ffca37939b01d660babe2d84d158a613c35b86ef158e15442ac8acb2f8a2682c27c3ff07da0b44343864d0c9e118c34d92d7047e0bd2c26c55d0a9615945658ac7134213640389606b097) (ReplayFast.packedGroup 6 0x178c22184d0b21f014c209590da8962042c85c2a5236138d60ea87b69c0f02b422e84d1241a018a700ce010c7218ec71a4e019c0e18dc70051efa3de1332c6dc04d31b564269b7844508be3662c83c3c5082160c63439830b20b20049e99797802e107a4e7d125034e0d722c4c1c70be90ea6bcb89ce84ff1b0c39a83a904fe17a42c4913ab207129426d58fd8d820d5c33a58f5857207cca2f427f8e6a09fc89d58b7946231c45a88bc70706523c1609373110622243e487ef23ce0e92c3cc37f07062e327c1cf87222a3e0a896c679150909fe1d487350d6e1ad42c484d70bd644240d485c904fe19d49e38483004a00849ae819105de0d149e8427f8752162435a85c909ae44b4349827f0cde120c013836d04d15ee63118cb6a0f70e0c83d4c29979e30a41be8c78986730cc5ed837d190944b61bc87350752162488486990dce1b8c86d86b50d860d143359777225a5c84c5b824ea95319ec56145898d6e445c26d81a930a50ea639a869f2276442435b81a307521624387985b222e06a42cc98532b12091495c45898d861c44bef85a5222d0ea639a987907525b8c39a86c307521c4489d86e50dce1b2c35a86b92f721a5c33e869f055216c486991170b421624bb0867526964ae4a5443a98e6a1a5c34f913b0346442437286e70d961ad435c86b72f7219f415485b121a61c3c1d4985b035e445c0d4859930a619ac49383652953640ca5498fd0e2e6414c7a8888a95352a4627590597064fac5f9560f8dae583ac81cca70cee334ac80c67931ff19dc55958fd995e19dc66f58fb81a600a2bdcc7350d2e1a1cc7d869f2f724422c7dc4350a6a44eac7cc927081563de24e8589278d55f6277957c9b5336a42f253138b524c4ac7ac7ef23ed63c61bb86c92df961eec3d948eb1df1cbcaa358ed88ca143ac75c2b90d31620e35c86bd0c9958d601686653106214c3af4ed5858658d2723c63b1da9390ec758e4304da391ac75c26f04e63a22c6fd1a702b5634e42987aeb1733b8c3118eeea7971ba434593cab16f007c03957d584165c0aa17c5ab080650bc40d57c586d60a04bcfc1a706c505c6012826505b6498489281710905182e305820910355e761ba820b0515485e2e89216ad3f0dfcb4f9732ad8f0dfcbf89732a6df367c9b78e38a99b17142f853f18e0a1a7a9b7c4471c6528b642193f10d4e18920edc1d503b60b8a187c6d30f8254ea06ec7fd104501ae18780d500d662dc2838a2d01b60374a66855d2d8e15742b080db0a0a141c36286c72f3a5e7cbe2971126de637abcfc561318e4bf450b579d8d8a63b452786c525fa2852b63ca3d25fa5e7aa66c6c30d8e290cb6385db0ab65334385870d1c5e63440cd8deb0bc6177c71c8e3b31721dccbea8e331b3e38dc0339175a2ea605ab63c6c30e161c1452992fd2d661b14363936f89ae102c71752f38cee28a2516c6c30d924f7c51698d325fa2dca516c6c90d864f7c2b0856531de26e2187d8b70d861b1c364830f137a2d5c2b5856d31e10c3e03586c30d8e0c3c97981310ad628b469152f3a5e60c3cc5b86c50e0a1b0c3638a33146e159c507920b31d54bce18798b700d61b1436382b925e628cc33c89a2a5e70ae42ed86c50d861b1c099856b1a7260cc0fd8d9f048e37da516d8d11bd50c3e36386c5061e34bcc5b86c31a6628c42b697110e0a19e4b63867719d621f615c920a861f62dc03580d50d8e4bf4516936f061e28e436186c7146e1b14519870b0e1a47ac33c887713461fbc43e819b2f3a06cc4fe83a72e660aa44f5912f84ca0a3a43ec6c7141e1b14519808b143a102c1ed8e2e861f62dc03580d50d661c3436186c7024e04c409992f31a8221f49e78d931b16361c897832b02ea0c3c1af97251b2921f6385870d0d861b24bce819910fa0bf4c7a52f38266049c03580d50d8e15b465e86cd23d621ac3e898f72f3a21f49798c4eb1ef1b1c3628cb70cf22ad40458677194128b636186c7145a348a43ece1f1b3e092c12482431c2637dc6d6887d1c0963d61a381a51b8944be36186c91b2644bc6c558cfb1a2633a9b7c70b31a24dbac79c1cf0be963c659992fd16a163be97e89c2b1db17fc36786f928b221b417088430c4963ae33b8a1cb1d319dc5a3522d896a48b2c5cc4631c5d5f5624f97d4a543029cc0b848b25415f5638586c50e1a1b1c1e293c70826163cb0a5661815a5f520e8c1d12cc162dec5c98b6b1cf1a2439358e58e0a1a62c6ac1af0be962f626b98d4b16f01acc5b98bcb1c71b4c95958bd8d8e1b0ca5080d50e1a6344b308deb2bb61ab435898bd0226384c29f83a1035e389ac5bc06b024210e40388d9f005e019c3aa91ad316e067cba48dceb16f01c406a98b6b1c31b2436186c7292a1b14b8c81fb31bb34e4a568d70b1671584c6e4ca399a652b465b406b994601ac06a98b2b17b044cc5e98d104960532c6ec5671a5d63360e398ccb1ab07342fd406b994662ec03586ad0d8e1ac4c6a971131ba105c2e6853ab1bb328cc5d806b31aa035438686c731be63742838a0f026204ccc68929b279e362ac6fc70b0e0a5acac6ecca331761b1436384d7081638a4c6e813131a23792c6ecca3317601ac36386c509ae102cc6a80d50e161c1436489b9141e0374c6e8d9700ce1d548d698d10bea379429b977b1b916376385870d279e63660cc98d7833a))) (q (ReplayFast.packedGroup 6 0x2e3a547d88707060dfc5c84a8dab862a34558951d151d2ac633c8d72951f1c6444188850fba21bc54791d9187630fca938c3c951f2f845f2952717c52a365428a9915fe2bf457c8e7f15f51db63b68a79151e0e14558476daeba2a341be8a9e8a6b14bc29a91828167198428c849703460674406912924e65c1c242828b08720d1c17c81831ca202cc7358e431e4e04b474940b38eda02cc79e827720811db679a8e9f01421db2059c0b31c8a1db63b6812d00d21d543ab91ad236e041c00280bd01023c4a42bc64b0cc2125c72c81a3033a546c406912924e6215ca3089e300e20a2c728904b1cdb3a3c6148a0b0abe15946bc4a0b94160ea272cc64b092e19841e58e6d1cf64c2472c8e871ce139ee325946113c601c41458465250e404c802901b04da3942736c64b0cc2125c1e58e7b08ca4a1c743933328c2007c01181e900e20bd4aef88791cda04c40958f689cdb0a2c736904b1d270ea47478a0bade6282a743c06f1cb139ee3258661092e0f2c4f193091cb239c6239983b07f6174c89449e3a8c20952041c02b1ce2020a1d4c3a913c539de73d812d1f11020e325802b0cc2020c73b801f046e0c9408e82cb261139de325802b07961984333808305a239dca308e8725193a4684597369d1f422c746ce8d06fe61e41c196fe9d1b5bb42ae8e8b973a0e145fd4e8996162bfc2ae8ae09d0f192c0158661092e08fc9058e81a252627c7374e7f8cb24dfa73cc12d026604d47b34e778d925cb4877989e9cb718ac314840128c208ec72d4e718c96198424b927309de44a4737c5d30a8539b6c1a89ae939f0dac4e74e6b9cd609cc1368f029cd73bfc1378f908edb01547358fa51efe3eac7d68fa3053201dc25a876c9cd702ac0568fb29cbb36441d08d948107192c01586610a32125c1e58083035a068c2e9852f0a6a44a426a920b047e09040a8847307f6396499980232306358c72e40838056192c33084970106482c733d129313e150a732c67715a1397e5528aab0aba2aba728d83730653916a0e8e448107192c0158661047e020c08e8857b0764c22041c2410056192c24b869308e608fc11c86610cce4ccc00f802303d2645c242849f0106044c0e081508107146421c80ff1cba020c9aa85390d81020e0418f791dd639447b88f751ed202b4139812d23f9020e0418f3720fe420475080350bba48b2041c8571d763ad47458e5f1c923af414f803b00ae09cc05384b50105215e017813300ce1d543ab91ad236e5d247828f9304e6215a72ecdb53176387a72dc11d1cb35c4c9844783823a4e922a1c5a32e55123639798a48057192c015843706970f3c33a410b8b5e129a01fc03f1efa123c77a403f8926121c779402b8c9600fc38486910d1e19d435d86bd0d6a0f3c0f58431046e0bf408e93092ece090c1458e710056042c736834b207e3e6482890470a7e06a409687831fbd0d2e21c85190062019473b87550f6246b41a5932326a23ea21a5d01f0346444a085cea71cca0d2c748402b88720f3c35a86bd0d76146403d802b0216123402b834b1d3e3aa475184b101660a6429f854323a2068c0d485e3017a39aa1a5c51903ae396472e93bf0f0a471c9918ead053e097e1a5825e9cb306a4889448d891a396a085c07b0062042c05684b100ca484c3af8817099a12142458e59052a0a6479c93612105396672c936120ee0a7c8474e599e6a0a7c7a1410b821602ac7a290952042060c026817531f5042e01880651cb24364085829f212139663ae87490eaa46b47339079210a3eac0d181a910c64efc7e7410b806201943aa87b103ae39bc86c825f03523fca015c4390a3239649a9810b00563e6c8209053209214fc0d4812d0f063f82015c07b096200aa085c10b20720a6481d410b852a0a7c821402b80aa027c909876d223200ac002802d090a02340858efe9cb301ec7448e871cb23a4c747829500ae12c4059876d0e8212149b08e429ce30f5c2394e6f80aa019486c87552132424414f93589ccf01ec83c9089210a02ac25d8299242539767378e7121b1123672e848d1ccd39b605580ad212d123605990d8807f146432592610cea1aec35e86b5079e07ac218823708720bf408e93092ece08fc198832b0486482c34f91030a7e068c0d48365091a39b401f90091d2200cc73f403f807e39e47538eb11d4a3a0273cce77202e3e0c8128fd5203e04b43c14e77815201943aa87b1235a39e47d893231f5139b682a8ecb1d1a40b2246ce6d091a39dc7469015222a4072746c031015201943aa87b1235a39e47d793231f4d39de8229007207a413c7cb8fdd30ea1e0a246c033091a39dc73f90031f963e0c055812d236939fe05480650eaa1d748d687491cf23e444318f949cef40e48008f8f1fb602bc09a91b4891b00cc73b848d015201943aa875d235a1d2473c8fa310c63e9273cc1290211123680c8f850c4604b42464e7783ae39dc7c19821222a3f4273bc0a91d564364034848d0eaa188c8d693511f6939b673c8e6d1cee61dc7598ea51d0939de7578ea51cfd39b67448e771cda61d474683a106962792c3bc1d70c4612347558e6b1cae608603d8057017a4efc88c98209d5761dc752c0af21b112362468a249cf33aac7438ea51cf23a8c72d8e9f0c460e840958a04b22f009c0f5862b082564561dd9320b227149408459118966) (q (ReplayFast.packedGroup 6 0x754154824d1dfe3b84057829700b204840a08edd013a1f0c4318eed034e06bc76f8ef700ee148c8e08109045612ec1148ef11de618c424b409d82ba3b9414b87870f52089c11482ff0c6218ec7768ef1034e10d49968519020d025677c80071c7e025404e940f22061124778409d808e1124778946b078651f204acef908aa3bba003cef902ba3b9404a80a91dc2067c0ce81a11dba3b7c77682ff1e7a3a1c3db878b2232001c8c7875b1d9618c4c234095812a0574772809d1de218ec226801905463bb43428f830f4b466c034409d9e7a0272342c1a103563b840948edc813b0274779807b012a097e0ae8ee507023bdc23080690eaa1d648d693571dda06ac0d38edd0a464cb4083409d82ba3b9404a809d0872118c777803304be3bec32582970d263ba2325cf3d02ba3b9402c91a900ee3b7c0d281a70c95097e15287a4813b0f2c0ae8ee5092e447c318809d1dde00cc22c80650eaa468c8e28ee70c1a19ac327409d8f9a125c24c84db25c21834c7c4095812a027477d83811dee12fc25d8ef11de6097c21c8687092d097e04e8efb012a0e0477b84bf1de2097c3aa8f3d00d10e060ae8ee5035a06bc0d18edd07023bb204ec095013a057477284c31dee06b40d7864b8f5a3bb2115c09d02ba3b9431d84bf04563bdc0d681af1dba16ee17f8eec84bf468c8d6809d02ba3b9412f8631238a08a41158ee7002a16ec76e82ff1dda06840d78ee11e6a3bda2ddc1ad1dee12ec188c66b1de5097e8d687b1012a057477283111dda097c77b81ad03463b741c0d47b1dc10c460d081ab034e06bc7708edd265a3bdc90884bb0a321984779425f812a02740ae8ee509763bcc3d681a51dbe19ac77381d904bd05763d58f3d02b90ac624c84da82bb3d140ae80af01560ab67708eff1c7d05767bf8eeb048608ec71f8ee300aa396c7bc875d1dee1d241c08eed05324d64779815d1dba067c77083a105623df4773866b1df50576775824307023bb414c8e3f1cb61d743a48f791dee1d6402a831104763b8c7bf878f235a1a147b38efb1dc206740ae932d055a51241368ef121d23b9a1c0cf7f235a0c440d581a71f063b749968ef10d0a041c77d864b266505760cf819d03423a1c76e8edf265a3bb41c0837d020e01dc0ae85bb23813e0e0d581a7035e3b7499694491ded3dfe3aa8e5b0f553df614d82b29cb73be47a280ab24890c4672d83109d97018403380ad08b2113477a8eef22063bc2188cee306223d12743c19f033a3b749158ede86233b2c71f803105fa02ac0308755235a3da477583111dba46d47b38e871dbd3da60d081ab034e3b847b48edc9ef306bc0d18f671dc13dc679e8e3f1dfe3b840958edd1dd60694121824b04923b7c7728ee91dc601dc02c82a3074202bc13c918a9e7b4cec09a819f1dc11a1634281a11dc23cf409487ab9d9638fa342cecb1c7e1a1403b8edf033a3b840948f668d0b38fc77682a70f5604a47758ee1047e08ec0d18ee91df23b8c77b80ab0062130c38a93bd242620e4226845908be1a147788eef1dea18c488147ab9c7e3bb41538f671dc206740d18edf1dee130c7b880311dc608e43d580ab1dd13dc60d18ef709860a9c02b91a901563d167a28ee89e7b3b2c0d78ef70986069c76f8e3f01523cf47534f69863e3b7a7b3ce3f01523bb47a28ee910c61f0c72d8759240e3b8a7a2c23f1dd51eae03b87ab24093cf671f8093054e0a6c7768ee9034206ac0d381af1dc23b749968ef7025208e4771803100c21d548d68f358a464842753c52326b5192e79a864b1d4e3bc279ac519004e10dc2928ef09e4f192c21b47ab80621eaa782c4b1077a11ea77fceb11d97090c7754eb19dca0684776819f0546068c0ce8edd1dee0bfc99692950f16463ca138eb0845b015c17f8ecb238247443d4801504593b2e007801120e93af640b99109d6712d490747ab9dd608ec77141098f564464084810705fe4cb40d38eec9d6339ac7714eafa51e43e2755c3cb21f13aa68dd932a9d4f06bcab14ea1802a089a74fcee91d27092c7754e8f8c7608a23dcc2a104ba1ee43414e87833a3b8273fc111063539ee03c941e9ce320e434147a58c721e94c854e6b84923baa3d2c00300221e923d6cedd26761eb2733d26d0451396e11d8eea9cb34be4bf7435586aa390e1bc826889f71bb4397839731cd0d2eaf58083ae2257b42b68567146100ae325802b086e19841a5402b8056192c24b834b086100ae213808300561aec27b84fb0cea44a4721822f005139162f090129c871354037c3fb00de11ca015c02b035e1e0c041485790ae2e464d5867b14492a3633c968290af19e43b6c6771341020e34480828a7315942b58d2e861b0ae4bce41eb991a157463940b38aba29fa041d33303d600ac0d786750106135473340838056069c99981e901061a7c15e839d06da0d8a041c7090e7a4852015c64b00560f2c24b86612a9e12343338e5b01061c1438387090e7a1cec348868f016604749aa853923064cca059c64b0cce198424b83cb10ae02cc379830d0d825c8cc4f822f048600a41fd84728a6b52ec64b41b198e60dfc61240b38c96215c11d828b0cc20f2c33e9333003e07a412195df016614d40d88155151a1db45c8867917f92fbec438c4906fa2fba5fecbeb19320df46224b918cf22ac65588b9f070a2ff2558c38306fe) (ReplayFast.packedGroup 6 0x1bbc37194a10a96536467582ad0cf62b62263c36d098d142617386ef1a9a4ae40f985bb0846142463e83830dc61b2c35a821316b60b048c6963b0f9655cc09580af294247cc05a97ca8a131bbc68e83730aca59c451e42e78b76108c37786cb0d721adc31882e70fa61fa4441850912ce3474b2a962116b60b043258c2b070a0c0c38c915d054a130c3b08acf18f91d868fb9733015e4f6c73d96da8c9758845ad82c112ce25941b684c71a8659c463e8383291e44c4a7683a5074616fc15286792391142636586b90a961564518962116a20b0418983850706308cb398c7086270c14291915c85cf16ec21186ef0dd219e4189854b0b76108c2848385058a1ba4377867906261f7437186cb0d6e2b941738d430b46192c09091d902aa165430e85b126e5187605e923485cf5954270882b05cd142637486ef084616ec33c831310561b8c36587a50ec2152c5728d4309c20b9ea5082e70f5619dc67b42e790321f2406a80ef0a122d6c16088610c3a0b9a3d5c08b0b5e0de40cc8155254e135423a97048ec31bbc35c86b70ec11e9637486ef084616ec33c864b06251d862a58ae518560de4263464b8dde5952189c82b0f92347456c83790c96349ca6884e50ec2308c1bc86b50d72099418947618d961ae416283850ab24d9c43f8a310c324774b108b508c9734743ee87c90d721adc2d184c718460e142ac8a310c962d448f297ef01aa0554b6785948c971ae4b1045bb8de21d845f0912d0de21bbc5e9864b0de2108c2dd91eb10da1f743778bd322921cf45ce976d04ae09945c69879261a21fc0aa85b10b7a60245ee47618dd21b8cb9a86f10dde2f4c35b854b178e16b495e45bb8de21ba437186b70ec216b42dd8be1257a5cd22ddc6f10b761e2e33b8bb88b771d8437886ef17a616ec5f0865f175658cc2ac89da8ec31bc4377868597a6192e2a58bc68b771ba437194d92e69131ebb092e488471ba435b86ef0846354a254c67915fd108e2a585591a6a4b0c52a43a984ca19d21d0c47f0ce90e061f88512862719d41b184752b4d0c461b69802855b083ca0742a18752282c1c1838513c9097e1b983b2845b1c1cbb1422b834e5e1a113c2cd309907a62a8855d18d9001e259812b0886149400380133209001e09584430a4a001a0dfc1e9062608da0aec7a5020d042617f8226820b1c9435a866e812b177425a8e06807f02a409a806280330a8412e4007a7a6107a001c15d1dca001c77a80950006041471f8eff1dc2006477b81ad035e06a476e8eed1dbe4cb415182ff00ee04243e284c7007d042600c8ef7035a3b740828e3f1dfe04ac7704019820a38fc0018439000e3bd400c812100e6011c77784511df100660038ef5020a38fc77f8ee10bc212d404a815d1dca016400c8edd035606947768edf054601dc04f879f04be06fa00cc0071dea12d40018439012a0064778815d1dca04240d38eed05460bfc1168631086a125c28c8ef300f646ca084c1051c7e05747728109052e3a7a084cedf000e3bd425a80951d4d0416001800708ba3bd2001c0071dea025400184b51dee04141c08e3e820b057477280071dea000c25a8ef7035e3bb40d68edd05fe068c77081a9265a02542f1812b007f097c0824003800e3bd404a81091dc2000c77681ab034e06bc76e932d1dee04ac29181070f1a205c4324003800e3bd404a803f000638fc11581091dc2057477280590546027c3cf822d1dba06b477b85e104be3dc40df425f87423a7a116c15d1dca001c77a809504560a8c3b0422b800e3bd404a815d1dca01dc04b8edf034a069c0d48edd1dda3bdc291822c8007042477080071dea02540ae8ee5045601dc001800f1dbe06940d38edd1dda04a4a3b92988457042477080071dea025401f815d1dca0e048d88ef705463bb434280690ebe205ca484109800e3bd404a803f02ba3b94758819d034238fc76f8eed00ee0a8c8d84095815a02c4156403f8c62006477880071dea057477281091c7e3bfc770822b08ca3be477786390bc63bec04a80191de2001c77a815d1dca016401f86610a32097c04f8809106e203c2658485225215e42e985c31ded097e0ae8ee5053a19ac773403f800e3bd4779803f077a6434265422b80323bc40038ef502ba3b942188435092e00841e183cd0a323bcc254807300f64cf409081131dba4fe477681a7035e3b7c2cd8ef70afa3292084c10902ba3b9415182251dda1a143d28f6882133cf477c825f0006192a04ac07900f60c4477340198212001c77a80191dba067c77081ad1dee17842f980950886147c5098113198104260038ef500323b740d28edf00ee05747728059033e3b8405881ab1dda0a8c0d68ef708723aca04ac0191dba06ac77680071dea12cc7b84019800e3bd4259815d1dca149400c8ee11d6206740d08e3f1dbe3bb4056885e8033001c77a80b100323af43c640198256057477299131f0616ea003c0191dd2001c7498e3e80333be40038e3f1dfe3b840ae8ee5052e02bc04a843908ce11a47788eef0c760eec00c822b097e1ebc77b8807035a108c2928edc813b0bfca394095800e38fc77f8ee1015e057477282971df201647358ee3012a075404e877300e662e43178021126e04243e187bf0f522024114822b0c6243fc77841099dc2218c77681a7032102760ae8ee5000e38fc77c8e6b1dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x143a9dac9e90cee27ca9d2d07b181d4e1eb8980290c2a4eba9bfc67716614da61bf91eca6b702bc3d95359afe20e929a9c70f0e1217c42fd85b126a54d5e38787090fd2220c1d292c727e546e61be82c526d60b943e387c90fa247343f495e330c60e941d18297017a04ac05791b9020d4d56a6b914703661f1c2fa90e52d594d4e0d9987aa6a317343c14e4d825639328f6c3a523da47aa99bd3370c514cf608d80d2a67710c4a065337a56a086c317532daf165842995d1292e861502991c201041a00a296cc4ef12914b1e0d99798a57b4fcc94ad1f523894a3e1bf976b2eb549b6054940aa48b0df4c314f6f9ede5f8c7c652438aca5dfa91ac33326d13e8e1be82c51f46523a916c1b31da9485e1218320853f0a8c14f9058a42b1ae42a0430b86160e72907d7fb27e5481e0f994b097fb1b54a6d4ab195622ff2902c689242d47161bf97ee8f13618c1a698730f1247128fec38523bd47ce1c2915ca3ab35246b651d381ca03cc0144f6980663da2084c2a30211001e0588006a3a304acc8951b3816264428d8c6d72ac146a6363957ca15302ac034501f8b5242a2782c4871e0923fe39f901e866b0cd447f51a58e5e639a216c6ef0859179e2f39902a32f0cecbea518d8c1a62828c5c0a130c9460e093981aa2ff147c9eb516380ea61728aac4ef31290f4637983d0a29b0ddcb8f512da7fa58a288ac0b723a943fe1b69784a1d745f4b7b50cf8d9e5162862c5a92f0142a6384977ca13316b4a8850978d925cb2802d0052d8121062d38840a12b0b54ad050918e6a551a65fccbf19a216dc665508fa8525d224f1c9e304a5422e23184daa113013c8b15085814606f2747c2971d1d0c5618a928ea107051cbe64ea18f0e1ea475092989c870db47215079809a0f1424f840ea0ef04ac8f95075887e6452768c6b728f11dd638a87749d933b2422594109d933b2422b8ed09d93431422e8ec8a0ab4fbc85450538b4a1cdc2f84fd981f203a4a364e759fb204d473a505187864692827c37d2071412e3ec86b722cd41263ea830287631ccc1d8468b8d1651fa823c1010a894116239923108e1410e1bc92eaa08303cc81ec3ff0a2540ee11a81f0a0730b148a1502d8dae0dfc8fb93e70e35409606a9642a0431bbc21594f4a03f16a4c79501d868a1c0a80dc73b27692576363895ca0331cec2d3954a875f0dc439e83aea02f01d402a80a1280d4056346929ca0270db42d181692bed40261b69612a00f181c1a19734a00b40142aa96c8a00b40142ac856519614016507854b1421400ea4f961b196a28c42ab8d1c8f6701e43d950018be257842fa4ff38dca58f27f0c103060d3f7e11091309fbb099c0f84fdb8b6260221d8c3b10e513f2e27789130a1e014420783c32d753ece8aa83029f630e2416992f49f5f0e1454e4e9386f63a4a7d6c2c510c13eae2e88fa989ee4b9a7d3c5df07493e96540916f15d51dae01c83e30ed60202350c5fd0d424e1c33843a187421aecc294fa3a6e6220c44487c90fba1fbc8f29733276e5d6a3a6c05b0e993e6e1bf91de9f33339466c855119913e5e3de86748bf312cc2fc4f95826249427c9c13124753e46097981c9f1f1af416b82d52c213e2639a98ea87631ccc0d183b09f0b0144a7e84109f074a3c2174f7f8046009cafa92d908213df602892669ef31a24a3f40dd897e177c28f841f01ba15c27b8c37d070a316a7b4c4571ecf604c8e9803e9e8b04c4928919724751dee05c877a9e7b12ec99b4f35832e01240ca4eff809e012c0cc4efb845e45fa77cc0c729e52e6e5c48b9a9def19ec33b8af09deb341433d8af49de719d49e482909de335246bc4eef8b92150a776c02704d13bae23f92788e9b6454260874c9dd30cecb814ee78bb206bc8c34ee584ca0dac1484ee38b564baa770c73b21d5257639d895c9dbf4ae4029927a9dbb0834a774ecbb1165db489493dc9d7b5f2cac092b5272657ca758d53b229a53b2753c68730013a7e20294549d27095c1a6460f86f20652216c60f085a1932743c42b27c139ee1ba820b2505396ea2d8e5b0aca15ac68e4e77b18e632a72dd45b1aa2516c2af8d22946f396c5298a370a8e290a735c67b1c7d396e72d96551461396e2ae949c9c7f2874511855d1451349e03a829504de1d02505d2ed30d619ba4b2d0cf1ced217e2779502832709ec0c982e28f7f1b24be4476187ee61f2211c3fd2486144a173c6b525b5098635b82e710be108c13045bb8cfa603a211c55925861d8433c8a4e84c3217c35b82e704c2156496189a884c3108c35b86b90dde0b9c2dd84c710be0db42d685590f7e4b0c28783ed07fe291c9cc826106c60d740aa964e90cb1394b3c485f8dde1adc17385ad10bd16ee17385ad0dde1adc2dd885f8f7e143c3ec83fd106f33dc33b8d4c8f8b16b4a1847bfa58657123d7c377258d16ee2dd87af0f6f15644f847b18cee305a3d7c2e70d6e4b0a3d5c67718751e96240866e8b770b9c2dd84230dde1ba435b85590f4a4b0c3d547ad8efa037a3d5c3850b5a5bc48ae88830f92144406a80fb23ca270a3d2c5bb08460e1417385ad0dde1adc3d2915d11061f24961851130725404ae847a58b76108c1c282e70b5a1bbc35b852325861444c1c95d101aa4daa3b0c5ad0aaa4b0c28783fd1425142645282e285cf0b9c37785090c9754d469745098a12) (q (ReplayFast.packedGroup 6 0x15645d458a589de59f2c27d0e10a21541666e950b19a5171e2d2873109e24c5cc2785c72a093a7e0698e9f00515bde1ba85152dee13d42798217040e00a2c50c5ad31b1627e00f8268b0d316b4288851709e6103cc34804d31ad62560d3825eb0bb3034c2e91ceb10f2cf44dc8559166961f666e8a150ab2330ac3bc0fb283161d6a9d914703e60354aa453d986fa06dc9ec9038b0d71f2431082e2b0d325ac2075865aa9a2cdaaa4d1112a924c72c2ed85d16790a461bc82908a8b06ac2a2569bad3633729eac1a527a961760fd8ac0ab9b069cae650c58b5a431407881cd270617ec2fa804d094606a4b5651738b5a1b1c8b9584d857a0e34399983f8386097ab4dccd30aa2330a892d0d322494a16c5f8cdca24b4a14c1f91252be31cbcb4d93c0a24b4a1489295f1308e6402892cca92be219ecc238abc8e4b1a2439792bb04ca1af435a912503521c92c1fd83f2941611e1329278b07f4a14bbb969b8d665a6ac1ac677141960ce8b78ba8a50b434c9424eeb8d1211fc0f78eeab05b1a2439791f10e4a1adc0d38594b04319ec55e4eef8d623bba942d2850e5e481499494a0b03b1b248b953298d12171c99491f10d6e069cc27581b8746095c1549394b01b19dc62658018cee300a942d0d325095fee2ff82c306fa1b74aaf88490f8e1f9c3ef953b07460e94752834cafe345bc5d657d5959e0d2abd0d72718195dfe33c8a66859f1af416782693015569e33c8ac0a95b569c6055285a95a32dc94286791569584623a988aa95b4a14bd096110cf252b46695285af924a12246c6eb0e5e1a24bbf848caf971a2439786ad2f495f2639790f70d5a5eee34497a5aefe4692bd0d79d2509195e3068656af3b169cb59c4d70e5e5aca964c5b125914d8e26b872f05724d8abccc72f21dd1ce61b985af0e710a460458290af1b0b0c867518d84664632bc3c08b033150560f7974330d14a168699284a4f349e4a3f980aa50b5e1c6508ca5180640546568ca909c232aca0a8ba50dda1b3c2ff872f0d1219e455993c30e4a0dec2d89285058639ec598528590924a143ef8475069a095c93c54158d9e17fc1629414af171a2498357878cee5e1a082c6890e5e041433781af0d6a4692bc3c67b157a5e1615c947caf031bb49e1977f835e1c929e5c4830cdd40569e5912920295dbe303847f0cea099cbb797b720650ce61b58338aefb06bcc04576f82de614abb5c1af25cd563e132958f07515d8e1b6816926ee1204ae5569799765a5c66e575da06660b4014530586da4c12b9bc7bd0d814ca62e39328a8ff184c2415459a8fe51623b4c36d06f22a42139c3f12fd5096e01b827303ae01fc3b4825aae3b03dcb8e572d811616bc888819d03315aae11a96aaae570eec1f157238e7a49d290ac6bf24295bdeb7b82f8ae3f03ec3d786bf0a215c46094902eae0f1674977530f8b3e4c3ab81d3250d6e505aa0dc36d28355bfe259841e9f0301ec03b8f80adef1afc28a56f3811a0642b6ac2c10db20e0ca768883110a472c3e487d523ce0c12b67c20b0f5d5b261be976f21b95b0615c931cad5b06549ae8190a63b0de498e519ba33661cab41c0fb06ee144c35f82f6acf316942f85673a7f61aec973564f8b4a4beab0ac26706c525ae028961486730994b6a40e381ea25ac35f85110b561c1c19c941706de593c071978cace361a433a56678cee3052b2acc190cf62a6aad3c679152141063d58c1681c7410407183ed2b4d593e167896aac870b141618b10a62b0ff489d8707262958f633e8eb0ac531cd4417562787361232aa9c2c30f924774aa98860ac43599c572854b15b1587e3828696aa3b0de41454b5996b254745b2561b8e0a1c2c2f85611aa065c62afacd690b6a35c2af6d89f0f993c6603a807b1e3116362c69742abd735c46ab85471a7157861b5835ca37f169428b4fc7a1c214527c3d61f2f7528de72d8a369e0710a4c414efd9e063e1c0528efc9e0702bc0518f029f83016c26091be9f7f3f1c7df84bb1f813f1e25f84b91f8d57462728c6e87cf141c01e83e6ab4f4384c1f503389fe40caa6fd0fd09f2537aad0c1cd0b52183a819c4fd005140be819902f0c824042ac8c4d908d509760ec829d04b955f69e297a1293d558e30a82630ce15586292815d825a0572897c36b225d552e27f80d2a227444cb6255478a4661ca688ccab19de0f7468851d78156475c94f551d96ea16f45ad551bab2235caa88c5b50b66332293ac6c724e9540e2b0855d157540c62ef85dd2061540602198a8a9eb03840c854f3808e104aa60c4f70a7d12de25b94c0a9df35042af8d788f4f09bc3d354d783461ca2a5dd11b30e5527e01780a9025e0182a4ec079052a4702a3fc5192b8a335c2a98a189e7701e403a8f3aa8fb1cbcc065337a66e5e2c9c9547b84ca603aa3cc325263d51de19b97aaa8b71afc27984f52cca1ebaa2cd5c51486331c2b48d50a8631ae435e864e9ccb3994689867b1605399633c8e64959b19e433b8acca85307cc8ee541f84c61854bd2541daa061aec40d541182aa4d62a06c67d2361501e30a81f0a7fb1b542da871aa7f3310c33b8c1a9f673ecc1d253e1a7f24f84b138b50a7f326e44e1855b13794fbe12b8350a7c315a42af8b32a7bb0df43ed9244a7af2e7c33b8b96a7a704541989308a77f1a1caa353b789de244cc4e91d30786) (ReplayFast.packedGroup 6 0x641a777c1552c953b5627c967c999703542894cc1867e4e2a659c29b2391314e33e81f31d61074634a80ef176230340e88cd70b8e339466e8c53167a569c15d85c719ca0e149429395263a095c0f9925898a71cf462991731975314e162838518a6333c2d1981c98a71b64bdf85b509c2220c9b3882b0bfe532cb088ce083a31a541b9873d01de171c66e85a918a64de40e84c5399ca3034a3b8b3d039e16a41b9873d17620e14629985d02aa61bc79a973f0bf5314e777946483a303bc65d8c0d0d2a51dc59e81cf199e074440f88e92d2d0746077869528ee2cf41b980db03a2286240fc4e1103e479234ac0ef18a6335c2e38ce518b230345d88cdd0d2a2cf46598cbb0cee19e46568ac12292330466784f1282a4b9c0db9827143133061c297bf0b6a220cc3d93eb2c761f740dc90d921b932ce1c286770cf232b456085af06f2022c6598ccf08fe622c67097fb09ba137cbd092e68d2b03bc6298cd70b8e339462c8c0d19ba2ec434a8cbb0b5a03ec33b8679195a2b04b7b840507e20b44b67469586ee0e1433b8679195a2b042d7981d011632cc667847f2eb25c1434786952ac6519c98e8217005132ce9b685b502aa53c4c3d4cb189ae4d4a629cc5301de171c6728c0d073a2ec466e83850cee19e46568ac119623854a324cb1868e316e0e688e898a703bc66e873b0cee19e4656907b1581303e3439306974f16d416097bf10fe61ac4414b338cf22b0a58bc5c529812c3e39d986c91d31cec26b85a70bf503be077938111d25f5407748e981de1e2647f8753857a06bc12f4619857a097a077c5c717e62c3c077878911d21d4c30c8c530aa231448a7856b13f5186616286d30b8e2c5c59980f1229e4b0c98b84dd174e6194601861910fd300e65f85b50b7a33025d3d45b25852cce2d694591226035407d8b33142626e490785df1da92cce2b58b3726d604ac76a4b1799a615ac2a88a11ab3228523a9cb0f11d20b142e38bf301de1e242d686d30e76431450889fb0ab23144277934125c24b6459080d50ea64002508c73b058a16b458b8b332292284427792e125b2035480085b126e661ec907812b13712846c438ba7133e28440fd98250a4658ea5d3c2c50ab2568455b4b3381f6516ca0b4b178b5a28542ac8cc309de4d0497092d916720354b9448e98b8e2fcc58780ef0f1223a46048551180e453c2b589e691d316b4369873b218a279c2ac8c0709de4d0497092d9162e035480082c10ea70b942d887530f8d1e262e38cdf18b61e2466c856b1f32453c50d4789981e0b1439d90c514361564664934125c22cfc06a936b237204ac0fd87ca81df2c3c2e38bf3174e300c3c48ca32bb60b144748cb50ad615445078cb1166621fc9b9987b020206cc07786212f5d03be07792bc966716c42ef85b527ba32cc0aa85a3101923a62ae834b2942332c59b952f110623a4599552f8f921f74a9e91dd31222aec0f9825706f254ba665c2c506ee03bc665937330f604040d992bd86760532665c55d058a1b4c2d88b330fba624412b976d257a33542d185ff0af6332a95ec7dd2eb6055433b8679194e5e1c55d4b33858a1b4c3e9886d11065f7418295270e3208840808f7119a91e2660185c7073a2fcc5878ba70e7616a495e8789189e15944fd81cd0bf6135cc064789b1e216a439d85db058a1e245999863024207342fa85b126e64facc3d920f2c7602bc0fe95bcb0c72ccc1a38a0f1c2a519455a95a183f6609409587ca8f1316a439d82c50da6568409081cd0a9617d42d8887f0e364dcc32c8883110a1f743ea87892fb95686c7885a9068e385497794650aca5b2c9ab89b90f9254f295ec5a90e7632dc62a98f11672159450a81cd0bea16c490792bd2c764fac06a815504f2568455e57a18b623e8a601cc0b180a5e8439d85a90cee159460198bd13cd2e9e2e38cdf197a2e9caf457c386f24bde04585af032d2e9e39d85a90aca286c0e6867725ee32ba587c5c7175a2e9c5878bab0ad615444e8914f17512c3e5d98b83174e16b45ca873b218a4e9458798a909de4b8406a850f2e5340042d8920e974f5ca439d85a9174e073433b92f717495e362d48710a763040c16283852762450ab4dc1032ffd4ec63e993730fba16c49d89862aa0b040c2de9372a82b61ec9ee85b127630554c0453ab8b4a4eaa30cd3670c3258ea9d2c0fb0b5a62e239fd8690116628212fc73f039e097a9c5c73f27154d8e1e5853ca0f7169c3df4ba7974e15944e84f718cfa444a5f9d07b172a41ec7b88bf2a0f74e941be907b1765171e86985c6a24b46948f886b903520d7a773d275317d171e2e38cdd0e5e449433c91491581171e2e3872f062244922c4c5cf0b11171ec6391252a0a5a6c33c85c7202a64045338a911dd60b0c55c914f156e3b9c27290cf157d405639791489dcf3b9c9d845c7ad3619dcc639125282a171cc6b98e726c65e3433b901519555e3616186590d9e5e348bd84dd2f85639e9b18c02b1af4d8c598569baa0a4494c6b8abd0cf632a4bce914f2d35635e397914922495416a82872f224a635c8a4899eb1af19e450a58cb8cf2267ac5cd45b0a215416c5c91250e5e452409095050cf22b042b58abab18f44943979172b17719e455b58b9a24a1b1ca3298b9282b5e74c805279a82a49e2c5cd1250d8e519455e867b2f3a32a2c54cbb113a2))) (q (ReplayFast.packedGroup 6 0x3302a57c3fd295d646e52d89dd07062812c8cc3fd0c5d51be14b946eb22f0fdc25756b58ca2193cc3396b4aa2f545c9cc591584024384b4980e92646545e1f69516aa3719645475509aa12546aa3ac16128e95bde8ee953b171d59eeb7b855d2cf5644e0b29322ad6f0de40428edc97df05bcb5b85970d7e5d82547ca8f17dd6446bb0853cb21b196451f5557821e5292a9ac24708e54536a9a9556843b0874109914cb217276c2b28bc6ac9f136439d964eb20f39dc32c966ab20b34ec2b28a5ab20734fc2b28a5eb1f734ec2ae8d72aabb34fc2ae8d7696ab55745aa58f397c615745e5566b8a7259aac75c071067e639e15e89e2b1af13bcb5d4c6b98d60df460e58cd85a2084410198c6979f1afcb5d42fb97ce15745e742d186ee4a3417d80f705a1631e1bb971d05a20bdac61c1af035614f23bac4c30ee91ede3db8c2a876b0ed40d083b6a9971364a654e878dde3a1ac5ed14d0c561af410e58b986ea0c3410582b921b60a4c127824d06764f3ac58c10f267534461ec8d10b1534ffcb9a58a5af5a4e62c50d2c328b13ba61098ee8b1271b1cc525887a79e093ac3ec3792a5950ee33e943ab0db2f842b589dc9a13342457c586ba8c6474ac34c7c70fa244c2c32c4990d35618e2aa85611a3d486639d9218b0bb1cec2fa58278ada1584519546da8da193a08bc319022d6086165928cb03b0de4957551f86f2547a73fc39b1cfd5fee025804f03355f660e0819aaf1f252431784f309ea474a942c10d01c24a12b67c21325054e8ea0791d3ab02085401441bfa1c2474a063c0c71ac5045e0df978f2d9e488c26c8ebd0e764ae41228239022e0c5c0d081af2745474e8e99416af1f06fcb6795811d7a0074bc783fd21c203a428957b3835e14fa12ac07106620952bc7d78f0dee28dc0df96cf2f5f3af4b85c6c50c0e5c2abc7c1bf2d9e3af40388331021a03840a7578798ba19ec55257818aba152c67b575996360dfc595573fa7264ad43145729983e154461156f79a6a154469256cf837e5a3e37b9734acfb1bccbd954a9a95232ba754c6c5256a3aa4314567980524ad4b08c3f30c514d460d083aea677182499d464b8dda0e6c2e78728837f06fc39d864b2cf24afc9a8967d2c221bdcc3e856d2d13197452b567d8c962e440df4ca9b04232a2b08c1bf0c961cec95f8b9126a25844b3cc4d92c9f59e40d1964eac23196432f8cc50ab2285a9a8c1bf0c9630b6277935097231cec862464b8c9630b4b088b90960b2c1433d8d14972306fc989957119da15945c85341a68262c468f4ced95b619ec6765677955a19ec6324cdb99b634842ac8a34862b035418a5611a90606fa66dc5650a962902616c1bf0c9655c4a418acc8c97192c66d8c2d0cba54ba66dc64b185a197465b865d037e16a439d8565319a2852616d2bf0c96336c2b08d368c97197c95f8659037e520c33b8caa837f06fc18cc72f0d125e020dfc3192c2219743258c2d19a606fc527968f0b5a13bcb3b41bf863230b432596110cba334c36392bf066201c40df52c5a62e4b14abf4c2d863230b4b3e856b14b559f618c8c2d0c96453c2a88d58a6d70ae4a2f4c2d985a0c64b45864b2c22197418c851909de16b49b5967792264a1ca7880e907da4e1a9b5c56b142130b632596110cba0c641989677185a453c078855125864c5c9c18cc30d6e13cca8483ff00e24dac1179398985b59dc198864b2c22197418c967d01e2154498b8c2d19861764a84837f00e2427c0d08152acfb453c32556778662192cb08865d063256f462a963318ca01c433d8aad05720954100820d21c24b0a325c3192cee59f43254d098cf63422b3ec3192cee5a2218ac315283533e633d8cf8acef584432e83190dee14e46518cd52cd7293c2ae8a32ac230c64b0892bf1ade15ac52b8551229e3552b08c319257e1bdc4024cb98ad6281a18cc3191972196495f961114a239dc2ac8d4f24e6630ab08c3191972584432c92bf0ad6154452092730cee289ab08c3190cb24afc73b55fd8cee33eaaf0c2b904ca4e5218cccb9066201c466a8659257e57846a7854b063234c2af0c33100e2196495f85510aba348418cc6c7037f03c4ad492c3029e054c1ff86b70d7e13d40df81a1063133560388331038259d265cd2bf0cb2197c66a8cb90ad6285a65cd2bf0cbe196466a865f0cb24afc2a88cc50aba453c65c55c784ca0decaf0438986ce0e24b3555bdab7a0cac15e873d03420dcc1db55bd86560dcc8ed551baa363582737c4f71cdd07be0f78672ab4f63a45b755a18d8e13c4360559987fe11cc0218516aaaf5a1c69740eb81fa03aaaa5c5ab2a96144428783f123a5552e2d584f321c2474c2028516aa5f330c2a58cb6a9e3624c28854cb8e76555c1d154c18aca15844dc5483a59a51de0d188e8a8b71c1c34c543b85521a62a0ad155081e4b629f3c67912fd4f762e685d328754bee2d481c525f54de69bc8d530ad629129bcc5512ced4afe11986f130610c5695f93e4837f08bc0df802907da0c5423752cf8b5a1afcb8983ff259d03ae0758028a6d7094ca4182a906f60e8c9f3917ca68315642a58a32a58b0fb48e952bda3ba4b148fb4235846a5e3a942c1672a95483e30695c6a2e716b48b951b981d23f1a8b9d0d91fb2244a86cc2332bf941ee215989ca0030dacbec4f9989ae4c74b8293f500a6) (q (ReplayFast.packedGroup 6 0x3e2e13390c69cfb19e4c1b4e619cfa04d40958e609cfb39f40968f8a8c9f183433890ed0c9d431ebcf835c9d9f04a47de437586ea0a4a729c7cd2539195e76786571ca541b633c9718a09319e4576421386ee084a776c661086e009c1e797209a230f64863865d1a213ba694390a2972f011c039498193020e141c18bf493032e141bf8b9684271b24b7e8212878f19dc52c42138d92084c1669877319a260430983c70cde4ee47748eed1e07220437a4eed84260b34c6694c70c260f1c337976126c53ba61e5842d29a628da1eac1690b4613f42408598878f22047748213059a63340b083630cd60f1c2d79224878f084c166897703ca3ba4a0c868702c20d8c3359475034263344c080e7042261dc364808d032e1c1c1ea83c3078e630cb6543d58c263bb434989e308ce0f5451b4eedaa6a1a7a774c88104260b34c3b89810695084ec6682131dd200840128027214a09a44bb820b05723c0c11b824c9dd3084c3098ee90cde25dcc5c83cb31053ba60108025004e09a48524ec9879e19ba736c6390c6e41b2109d8cd04260bd401383cf26665c8410582b904990bd61e598cc8427084c2d782f521de1a3c255810b010e6334013802507925c8410599310d264c72619d8cd179f184c5c4ceed28b10bd6c66847d0427084c17a86fd0d721ad44bb928d04065c821edcc4119260df45f342f585ea084c4c086bf232e1af436486b92ce10bd617a820b05720c3434390db04990bd610993a505ea080c51b91152e410bd636482f50d7e1ae435e967084270f6c10997e313010f6e1098ee9319a0f1419b8ec92cb6136a109c2130cd60c32109d8cd0d922f3c9dc821311021a1c37a42f7971230ca109c6c90cce63345e793b905ee4a3410983c5066e0f6c3778ec9066e1a4cc668021011a084c1e296830cd60e744f197cd1ca239b484399072ec93b262358ec90d290f6e1e283da979f63341e296830d722f3cb1f8a3697371b6438c904911092e265cd838517122fe2651cca331666372863c65d0cbe34da764d5932196432422190c699db3b246544ac599da19dc33c8ac49953640465450cb889e10f486543db8dca4eea1ecc3db07b234e2c9ed4ef2ddb1a1ca734c298c265c825c3cc292dda0dfc1c18b86b27708dc12858c7842639921ecc3d907ba344a1edc3db07ba33c2bf1c6b90df95d9626a8e64addf2964849c679135d421e843909304de3d52a8dcab12a363a42b65c7bd0d0e5bbab3ec67713a5571639d85faa663169c99854efaeda1834c4586872ec9531e0d281ab06bd4bce9798a58a3f3157469d5191a3f235aa1b7c2bd24450cde1b78337038646422a2c6b90d7e06bc2a2545988fa19d2a11c56514a94756a778a609de319ec68b4d499a923bc48ea85b31abd46a633c8d6885a3575c37c420785a2081c10b98c69edf184c35d967d0f790ed639e83b49ed702f40ae4ecf9ede04bc0948f6a9d9b3b3c230845508b63b3276ad4c71daa00a276bc60d23513b3e7678457089e3b5a767cecf08ba4322a02d6cb15be158c4d75351804a1042858c14d279d195ebf18e6885f31a1c32b40eb8d7e13cc07582f893234d444c850a3a8b2571485150af8b5612b274ec12d1f393a6674c86390c7642ba74cd0610c6e41aa65fccbf1d3218dc74e50a58f7a19c2723c051082132fe31c8e46894312842054a0d8cf62832601cc03197e544466c5055805e00b40014eb7a14a415422f84511d6d415675f8453214d3aee6ab8d690b7a35fa21dd0550876501475d50a3a14615a42a78a42a147294c2ab8d509d73508c75c443ba14610ec75b50a5a1623aec22c90a4962f1bcc08a8b16af1f168c95753af87fa5e3a95ad2b52e264eba422c8450df164e62b68555147d4e9e07893a6b26b64d42b5856518e103ce07280f32569618e8a78bd4816702cc5425567aace2f22305d42f0806182c10d8fc6a21723a40c1910aaf5b34ec2a58d58ad4f573487f4ce799d61544673555f89ca557aa97d8632a5d06febd681beaba35a9cae859378e1243129d3c1cd0b520de40cd808522224b0c9d39382b26b27f42ae8a02b26726f42ae89c2b2634fd4ba59704aeb35d645ba47bf8e5e1efac97c72f25955bce0d29843033e5bcac96ca050cf22672b9dc67918fd032e08f80cb2e755cb621983cd0a1d49fe050927ea677181499d45898e621622077c6f701dd5c7e1bc972ca4e302c493845f9815217e2063c50b018d5aae30896aaa217135c88553058b464c12ac7c36b2b1d58462d6971ea40b1734b7c4fcb8e5e481266fc5c719bd192e398864a8c131824b084f1980ee3c621c0c4f307010c4e36b83128e8b02fc3a243d1804a0f42693c6e51f9502960528d26ad73011c9cc44b7853612da93fc03924fd445635d96b89eff00bc88a477b803e3dfa099c1330ef549c62599270ae33540cb8c592b87ee55aac94c6c70b4a5c6e39d92caaa075c6ca81856715b1649e0448edcb24b0594b324c1f983e152c2b289ec983f27ac2ac8c1ea37746ecc91c0510825595e0e28194a4cf15842b68a389efb1b247be965724cd648637b966b323f19e4728591d8bf628da81cc38520715746ae88c6cad2303c42d6860ead175a2cb4852a98b5a4aa2144c2890119505e08f984309ea505ac85c1ab02a12f0e162835293ab642c2ae856b13a91a16342855d0aa22f0a660c371056e) (ReplayFast.packedGroup 6 0x5532779c36b04ca3bca745cb5b0aaa2cda377c6ef299139fe2ae9422997b499c65e856514352eee33c8a7c950f2a1c33d8bba9cf716742ca433d867a2b9a67cc4d926a532e633b8ac69963098c7794c33864a57225fac6890f492e5e61f8c270a8e30c2549ceff2bed0a26025828893b715acba249778aca27c23dbc6d3058a4dc21b4c3690f6d1aae56f8aeb0a8e2bf2113c2271a190da62b5855113d90cf633c8cf8864b0c942b5855113490c964d4855915c90bbe2a38bcc844f151c67e420388fe24e20f2cd3307be343207bc6ab209d03ae075836901ee0c948b882cd03ca1b249e098cd28ce11f4347938902f632e207bc22701d707941bb82ef01d639eca3c928301ee039c1018b8885df5e640f242cfaee63392109c6ed1cfd08465cb824e83cb0bbc0f289772c62079610882ef03ca0ddc1778211059e084c73d96cf13b50b3e1bb82ef0d921cbc9559785059e0cf49464977a2de084a0f2c2cd12ee631c0f243d987b25a5a4edd16f1cc914d629a8d7e93071cbcbdd47bf9ab634f42a38d74867b2a4c19b42ef867a0c94177433d867a0844bde8e64879f34e42af8d70863b068439442f58ce251fc33942f380523be4060853e8423084473d82ef81d61efc34482b928b50846bde82ef0422596495f8212847b0c9c51b421193060bbcc1e823d05ea0bbca0c836913b60844101898305961b241798f87063a3dbc3de823909aa030c34d866906c50bd611e82ef18650bce11e8e8b13b6260c17786f70d924c7c1798ee1146d08f64c182ef307a1bdc177898313b608f418e8e8b200a0bbc4c189db047a0c745fa94191d161bdc17a8203048e0f3cc9191af3052184c337869320890f3e123846f08e64ea433083cf18531a4c337431d8422080c16586c90de63e1c18e8613023659925face8b0dee276c101821117ea30a4802824708de32c49d4423d93060bbcc1e89db0472260c745821104060b2c17786f70d9208f41b4941918523e1c3de80c3197130a680282f5a44628da11ec6c913b608444c182cb040608f47c3861305de633211ec9db040608445fa823d1d160bbc37b9005275211bc17a8c289d170c9c4c14cb9872a0d7a658c66118512fd68d78413305230a2582ca8d16092e263de8b8900512e8e0d381af0b291e963de87a50051276e17798211307089c075898313b52a4e35a93493015276e07582ef03ca0b3c94649838e5e1a249a4980b0d6a5e92437d2451972437219dd7290a961574615430d8d9e1b4cc7942ef864a0c34113833b064a03ac39786890d921a5493a85ab05de144435b97a48d2b1a2419b86b5301619bc134802709050cee19280eb0e5e5f7c1779316861b0c94075833b0dee1b2411398f1061a28dc34486eb1f9649e21bac67715250cde3449278861b0c94bcc80ea844f0da4075821d87324492075d7bd31e203aa105ccb11dc103ae109833d066e03ac19d820b1d220f6c2b582a08417089c186825704d6084c19e833701d6082c10e8d79187e2f944c18c91130a1b6486e98810fbe1f8c3ee87d511121fa4bee915d29da0e9415284c3239108761058227061a095c109833701d60cec10e8375188229545f386d310dd0dd619b8213067603ac113830d04ae082c10e86cd06ea1a5443793a513a921be86e82c50fbe1f743ea87e9060a1f6e09583a48d2b1b3452789db21ba0b143ef87e310de1f5444495272fba0c148be94ed0626294411081010b6219f48898a3c86eb03ac109833b13e215949d28c22843b32346498bfb173a280c3668559058a624463e87df0fc621bc3ea88892a4e0c14181917d0e32087408082210b623dc2105c213067a03ac1058227061a095c19b833b06ea1f6c34a8ba313c2157c9d28bcc97471b6474590dc8d2b27dc9fc85690aa6157c34a8c3124e6309a3edcc4b14c22fc40db87db21b90dd664b8ba3193e300436c98910fc62224bdf871b0e32322c2d8867d2ce619dc634420b844e0c3412b82b904160dd410980eb0676022c2b5855d17ea3e9c9d28a389f4f15ac3668e8b276a4374b3e986c9d171f8c3ee88890fd23e9c38d4bf584260cec19b93a532691ebe33b8bf487b70f6cc3c8e8a844f089c109833d0f5e3992865c6870c1a580277bc6770cf22b2a113c213067a0cdc075833b0f5e089c77b8d7b14b22fa46bf8c971ae2310c36e81b730f65a7c2d885b50cfa59cc6b44f7dac8e321a3d7c213067a0cec3d78ef7a74a647a65cc25702aa0e823d7c21306764e94b35422786760cf4bb686870c1a53bc876960128624d243d78a36843b32e464740eba1960b3410e93a50d920da4b7e821306760b34a63833d01d6089c1a58a37084e6442113d11521dd03ae1668369044e03ac86382670cd60da426a85af02160fec1f591152d4d03ae1b482cd218e19ac109833d0d9203aca6393c10d1e042c7be910132221bd2113c2cd28ce16bc88a8227324a573a214cef71a0503f633b8679154503ae109988b0d0e03ac9b18227222a10a41e280fca6c70b341b482450476516c34d865109aa10a424197612a52599207ec651048611ba075c213067a0cec1b486c90d0e622c3069757047e516c977976d04ce08ec1a5822706d24e6c07e80eb2e96143a912c67f0e81465e2d8867d2ce5445616683691f165c72877c2270422080c87f808d045528ae33b8a2aa1970b34864c265139d)))) (q (q (ReplayFast.packedGroup 6 0x3bb6169926685f3622c3e682f89dd364c434794669d1b098c73f4e3f81c25f62658c5ad01e20de4ad4977525860ffc35d90e11c7e32c2745c085224939f635996fc95930b5411797408ec756a40789282861b00740b380e12bed02ce059808b06f209ac2d795e70dee185c07582b92d6e4c7489781f32f920e7418684d709aa03bc32f94b910da2b241a380731d7e42347a690a105321d8a564d7d901aa03c432a9494861b02cc15c93952e0a19ac34d40b381d602cc26a84d72bce16bc37b8617061a2b24188868f1cfa0d1c7748499080a1dccc4592929cfb4b0c35d81c106490c3673e80b309ae13541864e7d8166135430b80ef09ae159c5648555229e58fa10ec36d0439397e35b8982974f0db4ace8b5522890fae23e83eb02150c3630b830d01dd0c961b685af2c4502cea4180b285f71adc3ec40b381662d54ace861705f60c94939830d0c9e03ba17dc0eb229e58cc9618e8b21ae0bec26e86790582433c55f855515d12d561f8847d0215193e1b695c11f4e431a17dd76d1f4e53ba059ce7d03821bdc83686172bce02cc32f93970cb20bec07586f700e211c4327870906da4b5c9df951b0cfa3bb4c798b552aba1c6408988831ee25292327c071016611cc1f5847100de185c32f93970cb20bec07585af0c9e432ca918e6f16aa00a472f867d174e3a26ae08f8a974f5574c7995e71d1a2e9c38c88831d071f243ee90249cbf579c3de955d31e61a6cb0f90a52c5a0aa412b981f1d1a0e745d395c33102323a327d5e70c9d02ce5648121254601c4a5c886b10ee43943f795e70dee19e40598e891cbe523cb5494ed070640c42618e8305360e9446388c5246d4a4639792908c9f4a8c2d790450c1a1a1cc4593fb093e17640cb8161034e193c13095c30aba2e1a949c0eb24660944c9d90db252552de2d78087296d1d4e07593f5038a022c1bc85af22221d4c0cb56478c2a32c2919c21f03c248caaabc16506c5548e07095568d0b11f4014430d8ada159c33c89a885f71bdc36686d3061a1a14aec952305f558fe33c8ae4ac6315745774bef86da2fbab11d5cf145658b2af3c0eb010539fe2d194632eb939de23e83eb0c26588a1dbce7f2bcd070e27b95348107070c12f80828387070c32c80830e7a4524bed8687076e39da041c083159a070a041c1cf159e1cf41b992752cd2020aa2bc273273128ae0b280e10329070e1b98a2b2e46070a6b1c0f928ad0ede15b83b68ea7030c6b141c383861d4aa5cd1eb0df21b4c17d475394561d4c04585af30de069c5158753011616bc1b982b729720eb419f97888ea728ac3a99669159158b6a33867104ce00a2ae7c0ed28ad5726c9985650ad62d425f7c5af08fe2fba921c0c12c591d4e51581cf839e1d4c80c4e3fb1b20a14ba1867493b71bdc9218e3e92ef276c4bb8c22876f0dcc19f83b6a04b479481297eea28b572487f4bdb8b5a05a4bb180f912d64c3a515c3932702451456797db0cfa2f6c1bd90e7145619dc2b28cf284bf0aec39e81cf04be16a4c6a52298cf22a528a2d3070cfa2f6c1bd90e715192f6e15e873d307d0bee5f382fb0ace15445d9927317b53d6e39e8371228912de1eb8624874f0e9c25b85e49e673ccc3208f5a986f42f4320906e974f312461b8ba7187902261b5826528be3b9498a80892b825f14aef51979dca45dc04495c0a26711fc2d084f7245206a49734f97a9da465ca4743a184ca431a0b6c4d70e76169c23f9145226612ac0268287074205b47cb55c984ce577aad6c5b12ce54e5e2e392a38d1263ba8a2c5a108fe4514358859303524a8a0e4c1c9305606bc80c5279b13649e49cb559388fe0ea4ac786bb2ed5560e1c592b6aa9b13c4a9ad3fb25ce19f4b7d55298d0e5f6a9b1c73b270a4d8cc4586870c1a08e4bab54cd88ea4e5aa63c75700cd3f7616c8fdca98343943e88312a8ff21ac43b90e50fde1c64a1d83a2a8f30b4c8bb52c58d8e13c484a92c4a27b44f4a9354758b8e32ba8bbd2b722ee517a86cc60d21b1516e2bc9128a8b31f4c3e486212a75508e35d8594a833088c86a43258cf20c929c7c2bd067e4e3a9fcc0eb27694f76a6096cca7770af4c3f53b58cf219dc53445f78e6217da7eec6151fb91c9e17f8726a63f1cec98f503b8c2240ea10cc21931794c56309945884e713cc13942e785ce4c529d5d6c52d694e9627797b29d3f0e0474f535786fe4d5a9cdc0eb31451d1602b8744a45f16a4b2b512bb142528239fc3790e7d3ace075922e9d430d6cbbe4775854e1dd23a6c43f0e991cce0588eb28c0b1814c5845d78bae4f72393c2a31d411a561f696b887271ccca3e868905760e4c39391f10d721ab40d485d522561a529c5c6c727554dc639e8310a6c71364c5a535394e22d2633d8b4895931bdc8364429885219e4564531f89b21674a66528d86f25e3a941c1cd26c24a6a862c36d2b59043639890c481a30db4169816501c2043406880d2a4f319f4bf95267845e3f728d7c607278e19d28b8c6ed23493a1e1b9832d076f072c1db423384663a1a1d7c32b075d444e88985510ace3322889d11319b144962d680f931b140ee16a903aa22b0cb49c551138aaa354a298c1ad30110ec6379853126110e461c886ed076143be745914f2baa270a200c40107de43fa7e5c5a32f613e9e13393989ee31f24ac14f6f8d12603a745ce8b0ace) (q (ReplayFast.packedGroup 6 0x1bd43068cc3257e074495d98ba8deb183472994d28b93111c2e442fb8df247ac17d453199ca31641bf8c0c85f71b3c671405387a6120c37a828305f61a6c333862b0c52014c1e9869f0e0e490429885950346065c20a808c8f4f428c96d8a368deb0a0c17d869b07a6199c0d4946323a618aa17dd2b905f606a41e9986a8d232a7433d8c1a8b93415403143658b6e40b217dc6070c560f4c1b287090e1e0bec2e4466993c227545e6855f17c9198e1db91d48ca33ebc545436586ca1a44bc7436587a60d922e4c5950a6313fc8e943658c0e49ec33880532b964d2a17dc58f25720a0c34b86670cd60bec31483c50ba606b4bb681a305121b148e9824503225e9c78196e086af0a0c39d86970cce18a431593c700a60d5c2ce858f033a50aa1abc5c91cf608148194227844e33c2176d34b0d310a0e93d92b9050608140298e7f278d033e36081e3019e60a2141d27b278e163c95c805331ee181c2c685b105f61b1430b81a3035a17242e9908b09b610e423492db05060d5c33e86870d1e19ac957935d05da518429886f722ce1ae41b283730ca20bdc5c3854707b5194673086511c963d3c7958f431e723d5431d866303b2634c74746518ca23b147568ec71d2e3a8c31d87a68ca32174b1a90868a63014c37a81e330525b84b5642eda55e4b6c3628f8f0d821b9ca5595bd2aea0bb411d840182a228da176c1f3062e0bb40c880d5080240c417487c721ca44b4ba84401822e52d4b3d4357a4f64ae402983c50c0e19c4baf95cb29564d22141d2b90c0e1b1434992770ce20a0c02242fba3e249ec2ea93c684c302b40549026845b334c0db8c5483cf066c0cb80c310f103ee30b86f703da045c32f860d2eda03ecc1881e7045a02cc765422dab4208b40e8836d06ae2f6a116c4f1207903ee30b81ed0d0e1bdc08b95e731165db42d686b70f8a03ec07c80e901e20d1c059822d0f4a56240f081e70ca263b4128422d83da1a1c08b87c5016603e4c45976d225208b432841eda57e07b2116c1e7213107b6af3860d0d0e622cbb686f72cb208b417d9099004607840f681e704ce5844c499757306219441ce96ed0d6e098489492c30ad6154429883471f72275a1aac67918650bee2d680f929e24c5c35b8eca845b16b4877801f0046079ca3682fb2ead0566676804509aa52dc2c39696809f395ca848d58808b0564b4b804500a633b4c2081592d2e013c025934906da0d5418885ad04590d560ac9697009e012c9a4930519da0084022805306aa553c241988b275108b6116819d1dfd0d569a481592d2e013c025835502b210040e0992088030564732435582c206420acc6c502b25ddc9a4415999da1b1430b843903c249ec30383ef272602d41aa989708c611a49a4834906da10040b281ab03420e54c61822b035e5c340cb96e128c61c1c24181590d264bb20acd47d270a1bd4a3086f70cd2199442788530f221d7c0ac8e411caa5bc47fa90a91ce539067e68fd51e1e3f447eb84bb285919a678c8e630cd25bc473a8159234e25947da8fa11f7e3bf4a1f4965825604b47424669a1363b647e490cd1c8255821aacced24f607841aa8401269619a434d435599da078493d939325ba4c6c1aa8eb70e0e1a7c123828903420644a7a80c1048a220472889651cd53ade93d805303425a02721c67728e933b667685a90e764d241b692af2d2e0714bfd4ced83c209a4b53836d1c8633b4b9a98a90c0e04142d689269a133bdc6844ced83c203acb4b80450042594472184db1d6e1a1c2188cec9d6f0784b4b804501d61a6c12296511d6e32a2721c36d2d4e07842d78e4302c23bfcb4b4e439c8662a2b53c7350d864d241b6978d2d4e1cd436193c109b55a9e39a869f048a2202b4bc1e101d6087ab41d6830baa168cc165683820a1a2424182f5004e0874134567da5e21af41d4567987f25cd258ac1fb162949e60789937039a4a6a58ac0eb16294646269991693c327544f04e7990da21ac41590e524f1198e226866290cf12c42438866897f46b43fe852b097e5e5ca244e57aa124642727c1a10346528a726ce791c9a049c0988e569c9b39e47268e4ea6a300749a85671a772120a3e0c7c105d15996c6489aea4cf1adc93353658e0e4d92b2dc023003a087ab2bd061097e419ab1fc11721cd0a760ec829d0f65588e361872d21ed108e2d293b681e74b6c0798422aba7560436286072ba6588ab19d5812f6e59e2b11d58125725c2cb97982924f50e5e37691a51ede0e5c13446698cd219acb9055f996aa4e1a1c8c373072157de30393fa96b316c4a318b58aba70b4c314862b00a63e1a203ccdf0b6a33321f9c3f3080e5c4aa91d74b09551d8eb1999370ec5546e44491de8de31bc4bb690ed306152e61bc9612a92f58cc658509589de42549db541f8d7e0b54a789516a80f0b4c9dfc395256d4a4eafc8b3ca07b40f4a8b420185aa08024b5c5ad01f225ac289503d81f240f215bc2b701190fee1fd808727414a0e16a822f03c64d7ca0352678d7e5d02298c1a50a614496a839398a1df09cc9cc840501f2145a86bc2d3256d2cfe56181fb167d2bee0fd8afaa11b1f34a3584aca0632dcca4b8b569fb70b4c1cb92b684030804a0f42cf859e36027c5cfdb0e353dc6877856b2ba5339ebc08ce69e9b045437997c101c203b40148ef9084e150277dc2d51df5) (ReplayFast.packedGroup 6 0xade40891b724ad031e0638f02823f124c3b540c7834a031c0988f72818f06b409081351d2a010c03980eb018221e47aa90610b5a06cc83398091ee21dcc1fb80c720ca41a42f985e10a3e1a5408f939d0a7606ac35c86eb20ba5fd41ed83ad056e61ba08fc11f1a862b248b781172b3e44327b8c0c1024204d474a80eb10f216b4b2081ab023e5c042874f558b5a1194287964124ce03327a1c0eb01fd3cae249965d24ad17e629285f89e4f3e447f14f0f82e6402a781c12b1f393bfe01f875b0f3e4872778c5dd20cd3b662bc93c69d5b3a348354ea3a0ca3a8622d90689d2f11848344e9384de3a3633590589b7736ec3884d818d861cb49e04d7bac12401a437c37d23c621ba6add57328763ac252ec47f27f61aec52e98529a2f066412b94fe8f7f05a413287be99c30de48f5936906fe21b443b81b30fba1fbc97b83a3055205549f79394993703ac5a94c4786fa35d25f6c11710fd13fe0b384ff30a52c1e1bc8293051602147464a5d8b5e06a42c947bf867252221cdce9707362c1c3df815925723a4a3dfc39b160e1efc52e8e9316fb401cba3439b8736311ca438b7c94bb0b7c3df839b188e05a45f68b07067229725f6c39b188e2fbc7784b7d9af60e6c623826505723b623dfc72f0736311c3df8d7b2b66345ca438ea08f7f1cbc1cd8c470f7e0e6c62386890d5e4aec9a147bfa782631234ec2d327a50e6e6ad869d073616b42ed8ce11b0212343df439b9d5a326c6708d8101d62df46ad839b17da0df46ba8d1706f24ffc7514efd8552095ca8e4d759aea03548f287c70f9247343f4981b24b535d62d7808b06f244440cc81b328210e6e6708d81073633848b88d809ab72c1c7498b071de233846c083492c66008c1348f6e99c3338474b47b98b721ee2670cd5b23ba1f246704d5b9d5a326c1bf8d5b24b61f74670c7e919c11a7634e8d749ab707cc6ad82a904ae09b4a8e8b069ab73ab464d837f07464af43f481f30fba496c12b8275160e0a4468b86771ab533867568c9b23ee3bf4b6d81f304f22c1c1bc8ce11a2e19dc95c8d7a9dfb3ab464d91f705520b7c12b8271160e0de4670828b2852345c7568c9b06fe2df43e387c9239a1fa492d91f704e219dc5838d5b882a35ea69ec37f011633843f487c90fba4794a7597ee99c35ccc8fb81b305524bdc98e8155240d29765be869d1aea360452e8d5b19c260242a38d3c99c33ab464d815502d2311c94a8f9a94bb168c7568d8119360c8c40692df02aa311cb6394b1238a0dfc16181b9036e1f7c3f187dd14ba1f5444487e9292647dc5f690eb226216e49ed469d9d5a326c670837b1dfa1a746c0838321ae2fb234ec6890d393bf634e8ce11d5a326c623837f0d12360234ecce106f61cec7568c9b0d3a311c1be837f17da4f0c6c04ce199c21cec2d4981d1af606bc80d84d731893b669ca98c49d831b1ca324ce186f216a4670957131513386ab88ce128ca1b1c15c8e271f32102c6888e228d3b0ae439d869d09ae345c33b947b1af53afe2d692dd31513ade39e91349d5b3afc6ba8eb70e7a452469e855f1d593afe12f8eb7960e3bc42d78b072f623a4a756cacf14b93a8e33b8d7a9d4319ec5834e9781d62df2749c6791af53a3e0ac976c9d0b3a440598ab09ceb1b7436a8bf09ce7163c2414e6ba8ca136a72bc9c51cab19dc4dd4e538a9a151c4e14e4b8cf2265a720c6f7022e579c1a34cc9a666009c793487b882e332412082471d324134834887b2169332676086371d7d331e3cd87910f3a1e1c05e987302b61464662c5790bb1330e05c857d1069314619597aa980f05643154be581f243825edc6f71ee252525d4d7690e9d2e1e8a591e4966b040c8a193730faa16c43f594f70be92ade36c83032dca45724e7c2c1070658da427c4ef0dca59041fa84312d751f16bfc8f9a8107213c4e787c518a2020c661973510ba020c66187c518a25cd44f0c6c506e61cf495592b90e7249ec0ac91ae8f8b1f1466489cf8d12020c661980f0c0e273ca55808319864d2495c49cf8106330cc07947b1263056495c47c58106330c3898931180e1f1433e973502df4bb4303953924f609fc24c90fb124e05bcc0447c58e26020c66197350f8a3ac4c1947c59262301c3e2960f03e6273c9f482a928be09e455b49cf87062ea43898083198624ce8b7973492631f14b0782c306fe24c4a6d871903e6220c44487dd0fde5bd48fb8257055209b4a8e8ab69263020c661867d0c0e603c12b95512db5020e3e28cc5126624c430b85c71992583c0418c07139e2754663873513c207eca6d943b2579278655b893112661f1466286170b8e3324b078083180e273c4ea8cc722de3e245d4867d1d6253b40f9888311121f744ebc7ef30f927561bf865926d2538c33c90e710fe1d3c0579530939f020c60382c30f8a185c2e38cc92c1e331462889cf198e074432c86f926f619e443681f3156e0cac3ee837123b63a4cc2b49cf8cf22adc42ec3411321020e3e286170b8e3324b078cc50106331c32c8679156e09949b581f322f2214e15f89ce8107185c2e38cc9010631448b7873517520e0c4298ab703f63ac4a1d925290a74dac1b3cc531f11020e0418cc706821b0c1b382bd076a4eca041c2df0105213e0758b348f8b1a1c306988b2eda1f343e29537273e43ec24c892700a60ab475094ee8f8b))) (q (ReplayFast.packedGroup 6 0x57ccac086bd0d6a18147544471800e07841a594a1001204e4238933b0c5111c60f080071946002482f83178c3e41a20f0d375000e03d2004c0070012528407ad32f2005002628c80f520c2006c0f08e95089611c4242850d20ca12cc2fc80ad20160024403875f062d002624280f520c2001c00d9817083e418c00490e300c649f479445f98966112c9388813237a1d6420f8009007d143600d84a309323ca472d906288e303d4830844b000e006cbe383c520c6396cc0b8f291006060c3cf900b24a20f8626d906483c3146407a906100a2001c00d911d00e604e48058f9d0a7a0784be384db078a4194831844324a20e1e8cc981683c303d4830801b090a078483292712cde49420f0c00701d616bc24285b101ea418406a801b1bf61264831932f159e5254aed81e123a261cc8a38fe30f8e05f48729401291e57a20f0c4b9077e512c3c240f5800e01448ff83c31bf603d40f08627223e5b820f0c0e12f9a094207ac00700a247fc1e196330819031e02891ff01860f0c9d18430800f006c063906503c23a8400380f483a714642174007800e41840e983c3018e41942388e9503c20e1c7ce8ea10036178c805842f0a3205cc7f1987322321d6c18bd18b062d074e2388e95018e41940f0800720c23a84281905f07c2006cb30875f102e1d6c412857110ce14640e9447183c2010c0788072870f031c8328ea1018e41940f081ad20ce177400d80f581e2284a003c0c720ca001c28685e31e05001e23884ef0a32031c8328443082e07847ce853d0a8216c437986eb0bf23a5488e804300e6402c07a85e3000e2cdc66c8bab070e0b0455b45f980364df42fc9119201661cc2f7c1731fc514362388519018e419422181e10a06006c5098571027220949be8e9488e3031c832844303c217ba15bc76b1f39094ec398f9c83c303c406390650036078428683fd08e2094c23282b7208a0f8452780fb14a50ade887904484a741a400d9061056e2204a29825288e34dd406381e10a1a0ff4834906500361f6423896070d2a3a04831848b1e52060c80585e3149e294432c8a528fb303a49ba8519018e078428683ed07fa0144834843920ca140c00d84652c0a418434a87d920c639bc24147d98036605c24588031e5220940c185710bc6402a34aca2514521964513450da0ca006c82f957f08d644a4831848714460f862f185dd075a402a0f0d069018e006c6fd85ab0fb249cc46683f72b2e566435b90e10a1a417c23986fd01d64fd461983e1206a091c0f0905b20b209bc794818d28010f86311968b2cc9074e3e69062818f031c26d80f103a60f848318e9d2afe1a5274ec43920be0ef4281801b0a324a1c0c78f290072123c1f187f30ff61ff43af9817231628ee83084671d291a56082850d80361764b78906687c3031c0e9957f0906009c010909883a7031c285908b20c2074c21c846907da0f8487d82b70a863a547398fe3034606b48058f9d01523daa1f0c1d308d23a5421c80c721164184286850b00a2140c83183e120ce041434a85190dff5e4c2ec4695803637ecc0b8e5b100e3ca43af935d215249dc82d43e1877e006c28f80dd1cb6402c18bc1831e51074e26d80c79bf6031c139831720c2074c1fb80510a16100c881911f24ea0de475982510ee60394126869328d9074e1398dfb20be5facabf86b70d7e13bc37f8f831d5e10dc74a94d903a606b40d590672e020f820e9c6b70dfe13bc35f86bb1f3a3b4434a81d320151a560d181a120ce0f863948d490166013a18bc4850a06006c34a900b1476417c21e83bb01ba419c0d781a9035a0c5c7f18f9d017a149408387850f1a1fd441383e1016615ca51dc6952016140c00d849920c60efc51d8e8d1d2a112c06e825a9d1b04e43b94e5b88961dd251dc49920c61a5480585031f3a28ec521c44920d128ee29283bf00360374c0b9067100644640d4876bb0e63f8a34ac01b0d2a128c1fb850b0932100c79490630ed6447409b8e951f3a112c2928775a2ea462a3b5c01b0ee63a5422585c7033a068c0cf8a1b3012419c8828a3a8d2b006c82f81a302e6067c8338fe31f3a148ca5d917e818f03c406345ef81060ade292851f1f3a096e0d6906684a72904c868a4283a710e42d584850a0637ec019803f0eaa1d5c8d687f52e560f8c8308017077a58bc90890632756148c3359067315a1762063c4d50b565f3438480379bf6500a00dc0c72016006c74a819f1d39006e063900b038a00dc83281210ee6096c7b997cd0086119c0759061003621e406080c72016068c29e88811cb5006e063900b02e63f8c82f83bb00b6094c794803900ea545c0e981a3033e419c7ce917f017a006a12dcf55024e3e7201bc03704a7031c80581831ee6049c052c19f1f3900de7aa80371d3a3a5201bc0c72016068482e81a320ce06747f18f551f3a015c05282b720be3ca405380750242011c123807320d240d421c84650a4641841298037014e4a8412d8e8d20c5094e8358e990ee9029682d81210ed6094cb57824d1eaa3e7415b905f024e3dcc23290610a4a12cc02d812120d203ac79480a520b2078434a94fd1ee253cc24285ef10213dc631394ab02b13d560638f03833e402a408c0a723de02023b5c12108725aba266c45d1d290ade15b845120d10ade7948493014e031c80582b7099a12d41d6c1a320cd) (q (ReplayFast.packedGroup 6 0xf140d0805329e5029683290610966110c00d90670bba134440784bf01490206053801b0bc646cc923881480ff001403f84011d2a0784751407f88721f3428c8497078a00147b9801b00fe3f8c209841f090a126424e849f008e41947948073006a029c489808108221d949d18787021e094a03fc439078a447c24b87cd000a37ec23991292bda162c30680cf00fe419426d940f25c2102a03fc4c50872001403f8913008e1032239c4390f9a146424b83c5000a121424c849d093e3ca42398f9d00fe0324489804727461042239c0051ee6006cba48785033a46dca1e900a883f3a5420084390826126403f4413892e1834894980931f1100621c87cd08ba419487d84990b1e52cc26d43bb8a6e1f321c3c0051ee602e492e8754856b00147b9977b0f0a46dc248943c84b30014a4f8f7283c30f140238469288d06ee0028f7301723e740dd8e9501523dfc099879320be056c2bc90fa837706cc002814d1f3a3dcc05c801b0ee6417c91d8779235a6214c3990610a323aaa0c3c0af0375050e8bf961d247504e6242848b081a01347944137803604da063d661241a219a003c033007d00166fd8007000a3ca40248039000a3ca4003818d1bf63b8201cd465011900b62d4846330ce5234c549050800b00b480580051d2a001c2ed801b210a1e743ac8e97231500b6002803920be001c0b98fe3005a029203fc4cd20c900b600d802d0bd6419caa387850f2261c42bc857d21f6418a016ce9520ca41a4016801b08be00248c5848509161d54831878f1db261c2002c00700fe001400385a90366571205ac1bd0a4a11cc3cc4005800e00e482f80b50bb6006c2348e8d0ee644747ce80f1201606f43ce8787000a41841e180c703a61daa002c03920be3a347ce801b000e176c05a8469223a402c0de879b236e1e743c3877301e216a4292810730e600147f1808102fa1214985840a816b029c0519065201607343b94039800e00e4051807f838a402a01cc3d7000e16a401c8f9d00fe3a54021813925b2505c933850e80ff001c2ed801b08ae462c3ad879f210a3c0a01cc07f0a321494291906120ce001c01c85db003602d404087670f3e04de0de8470816b124c247906520c613643e6407f800e00e400d80b510061d9c03f808120c212142479063225215e409b861d1fc504de89480071bf605f4b8340b5800e176c00d91190f3e61cc0de8f0f1fc501fe1dd843d0072176c00d981922fe107cc0b906520ce130483185eb20d6402c93486931d26416a01bc1a91fc500268c580a124f9001e05a8009000e01fc8058187030a220401b8467028628dc0d1951480ff04dc82f8007001202d40f082b5070e41841dd805b1e52028c834803900ea10e400d846f1102010c7ce8525080214f40d48fe3017a61cc8d0924f0f0a1e348db880700fe4c8412c8eac8803001c12d8008870f3ca405180390872006c2338e9523161d5c8db849501010ad605a81e1026e417c0048dfb031e62340c1818d02f609ac805871124ee3f8c834868f20b601dc83580af0536475c3a68a3a84b701c451b41e1826e417c00381e100863a5401980090872096c00381e100863a543ad879f035a067c833981320150a0e349905a83c33e7405a800903c21464291852520ce41842338e9520c604dc82f8007003649fc794818f030605ec0a88a370e02583437e41e19f3a418c09b905f016a002421c801b03c2119c83098170ffe200c8db911930e63f8c0b9817b20163ca401c80a3286507867ce906303c23a5212dce950036019a0f0c13720be00cc0048439003649fc794818302f6402c7f1919b007d04de05a80090872001c00d805108d2118c74a9061026e3e7429281e120c61dd4c0b8f29100644640bd876a83c33a548308f9d0a4a14341e28413050622040d098c3080104de05a8051000e04dc24c83c5082606ac1414137800e002405a81372016118c830906308d23a5421c825b0a3e0e1cc0941378182014409b8f42816b078483381a303c2419c004800720160ad402180b51f3911ce3fe91ad083e005c08342b5856a402a15bc01b23161d6c3cf9084856b3a54925906483c3419400381e11f3a010c74a82b52496402a15ac0a503c3419400484390036148c0f08e95056e46b42398107201600147b341e18a46040483285dd0b62078482f80090872006c23290610a7a0ad451e814320150ade21c801b056d11ce00d91ad2a8e17ba15bc0ad0eaa01a20f0d065001210e400382b720ce078480584731f3a010c7b48e9488e702c425a85dd08e63f8c05e907688e705ec7958f2883c317bc15b906720ca07847ce85230bba0f5c0048439000e006caa3878d2232209c3ad85752cc23a540a18a3d20d2597c93d990683c3001c02181e0856f0adc238c1a3201507860f08e94856f0f5c0048007056e3e7423980438182010c09c8f42856f002415b8e95016b01c48328007003603ac43c80b5018649447f1879d198e1e1c88381070a3228da15bd0650bc602c400d92492cc10ad605885e1097e467a0f0c01b03064a047944009800e0784004905f08e23a5422b85f90b8e57a465180330696528406a801b01d6019ca4a87550eba46b43a482b72bb2181415a42b78a32006cb3a811502e60ada15ad5db057a416c33c80ab056918161609869228d17e6003800903c20d2ca50862f0c52) (ReplayFast.packedGroup 6 0x2a401f83170eb60a6414f879f20b600b409b81a91e52178c7f1828120ca04cc901905e80170064835810f20ba419c0d9800920c600147b980350016061c14c905b048e06a40d690351fc6053405c80b50ee641a482f8623077a3e4c1f387fb0f0102d60028f7320ce0064835803503523f8c05c81ad1f3a06cc00d9065002e178c7a28f29016a417c12990608017419c0d9800920c600147b9800b00b641841419065002e3ca4129905f0a0e121c0f0428380b6418402b8f9d0a6e00147b9981508ce10bc82f93cd0a0e24ba01ac0b1015e00d20c3c01920d6043c82e800920c601ec40487990036061c9288035a0b61a4c832402d8036005c0c382828033043c82e906703660024831807b000a3dcc00d867d054e006482f802d1e5200d40518017056e0c5c74a8773029a6054830805b077e3f04952887b0f32061c82d431780aa0c5a15bc0051ee600b479480a30032417c087905d054e419c004906300f610e415b8e9500aa112c8e090611efe4a5c7ce42b7887200b47948017000a006482f906703660a260238073029a60545219060805b006482f9067036637ec1448439005a3a5405090652406128c15b402d809a1174225906520c2480c251908b06f200b2144c10f20ba0a9c004906300f600147b982891d2a015401780a9062f462401f42898032417c087905d054e419c0d980051bf6094c830805b0512419490184a308d20ade1bc85e909b50a26004906300f6006c91c425388ca4a5c8584019821e4174153800920c601ec0028f7307ae141c0a18e950032002c02d90610376078424390652706119c49741e18012418c1de80051ee600f400d83e30efe1fe20e3c48f24bd006600c81bb88aa41a200cc00920c601ec087905d054e050c74a80051ee6141c1eb9067003202c405180af20ca3ca482d906903761fcc3fe907520c2119c12385e7206a18bc28b97b88377002483183bd000a3dcc283803d07ce0f8c3118485051240d200cc00920c601ec15381431d2a0ef40028f730a0e00f400d91c10ede4a943be87f7238e1e641f18485091e3ca4020989904d6061c91d905b002a4d3c00c90588287015422b80a92312001a087c1af20cd033e05c8fe28143001421c844f08864f3c82f9061012b4a5c0a640818fea202c243946907ca15e430b85c70bb101fea24852b0f1a201c9374009800a025479480090082033c03f905f093e1194040407f819e0f2c03f8fe30142419c0028f7301720254794801b24761de48d6878f2306056c7ce85790906126c8328f451e05033e050906720c2147cb2b8009000a3dcc03f8fe301720254794801b0286417c24f81e120ca177476c88348013028483380951e5211d46fd8e950012043c05580a920ca416c944900a814300147b980951e52028424f905f0a0e00f424d9065089e121403f8fe30172006c91d87810ff60c5c1f440a1800a3dcc03f8fe301720254794801b0376417c050808d004248ec24187790af24972050c1bb20be01fc04a8f29019e402c0c580a0819f00147b9807f1fc602e47a280cf20c9028600280a0837701fc04a8f29000a4d84c7b80a18346183a03fc07f0352419a03fc0a120ca0254794801b0bba05d480580b1037a1e8440b811f20be01fca48411f8162177400d81bd0f42205c2279490821f3a540568008814302842c881a90a85028604a8f290352419c24d80051ee6006c9e49129090605d482f90610772402c283843d01b90256050900b012a419c01b80a1201602548338017019f06b40dd40a188ea033c05083ac819f00147b9801b021e0f2c08f905f0a0e005c23390f9019e14647ce819d1fc650dc91e9872823f00140f08016821f41840028f730036005c0f0905f0a0e043c7ce81a320ce45fc3ff9195286e06947f1410fa0c200147b983ad2306446c8bf40cf827a00147b9801b1bf61f3424b8073268e14cc023903501d618b4887851320be0d2c2838a0f137a28cc22781fb20ca268c1bc85ec812b11d405080051ee600d400d8dfb0146177c9358017037a12140f0879d20be46f48bf906108ce0252050ce950142002204ac7cd2252136c80f97068013418c0028f731d2a00bc00d8009012a4192052ce9520ca00147b9801b005e0252030c0051ee6067c0d28f27201500262d880051ee63a54017801b00c2002426d843900c61d543fe91ad23063e74052908b20c2595c834851f084a06ac74c877120ba19ac14f40a5800a3dcc00d905f0a0e45fc8309129262e067c80581530bbe28c2004c0051ee600bc00d848509361264794905f08ae0022030c4d70bb616c40028f731d2a00bc00d80610eaa1d6c3fe91ad104a460c7ce80a520be115c283917f0ae215dc8308519225215e48348117034a3f8c73d957d019a071c80540a5800a43ec98b84d931f2181c2054081878a5114894407f888601fc8304017a0ca029c0028f73006a006c040905f089e141c92b811f0eca005c3d64081a0ca00147b980350102418c24584b11d422042040c081078641940028f73006a006c03f80a520ce177425a88111c0e121474a9129008e1194a2240a5810201fc83280050346402c2f182b71d2a011c232807307760532040d065014e00147b9803500fa006c830844309662044242848b20c60f14040900b014a63dc739858d278e3f8c2888579019e3a541c385c8819f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33aa00bc38327d1002e33c867b1a5e161c67540098d9e39d2002c061000a417c00b801908c600f40524005803210e40028f73007a3a54017801b298e00147b98507003600f474a800920c60ef400c802f0872002c80587f5232a0f8c2478f2902ea033c91d4019807a3a5401b905f08ae00b401b905f0016402c0049063000a3dcc00d92ff0a0e283c00c8485039a121c1f040198036001401b8f7320be141c01e800920c600d483383bd1d2a00bc005900b07c61fcc3fd87f10ebe3cf48c580191fc500d6016803720be00f474a8017000a3dcc00d85370a5e053c289850708ae283a016c0170016402c21783cd00ba4194016803920ce17ac01a402d806e00b201cc0051ee600f474a802f0036019c041800920c612ec01c803720be0ef40028f73007a3a54017800b2016006c3aa87570fe21fd41f284790c2e15e42de85c71806073450d403980ba419400b842f004200dc82f800920c637ec242848f00723ca202ec00920c600dc82f83bd000a3dcc01e8e95005e006c05684532cc2031c24393ed0eaa1d5c2ed86170fe202042e394692a22419a01bc0170786074c01e8e951bf641a402e906500fe3e7401b8f2908c200147b980b7007a3a5400d918b0eaa46b40834037894600da03fc00b1e05017683480051ee600f474a802f002e0024831801b096202b422f80630ebe205c02e8f9d252e3bc4268405d803600f474a906908be00147b9802f015a018c3aa91ad2e9100f600b800920c60174832803d008e0f0c232807303a641a422d808300fe453c09c407f80fe0186030906680ff005c01e84650786002c805804700e604f47ce81d30012418c02e9065096200147b9801b0bba460c847878d0afa205c7f184cb014e0062030c00b08e100f602e90650012418c0028f7320be00f41de844f090e141c1f187f30fe23c1202ec01708ce002c80580051bf60174c339103008e1dcc09e806123fe4cecac08ed5034660ea030d40925c2136a02ec0051ee6417c283800920c60ef401e801708ce002c805801b00ba04f40e68f9d09b602dc24280df0f021fec834845507c5017600293831ee6417c283801708ce0024831801b00e64f3c9a38a0f00423ca4218848f221e18b450e8a332dbe19e4a024035800a5a4c07a912a803305d479440178016402c0cf8f9d20c214940028f730012418c00d97490f1a201c52198168017006c005803520ca02c42f081bd0f3a0184005803520ca178400d80b1002e3ca402e905f00fe12140de879d0f0e013404680190366002483180051ee60f0c09c840f0b5a183c0d28f9d2ef6146415696b080ff00d400590650bc202c400490630976006c2674061806a419483084430012418c1df91bd006a419403096fe80bb00d4005811f20c90066005803520ca1784058800920c612ec0028f730872006482f803d077a121c26588130fee604200cc05d20c210e401a800b20ca17840028f7308ca006474a405d887200d400590650012418c00d83bf0a3e5bfc401879f24a100e601c84da807f017406f4035806a417c0028f730a0e00fc9c181bb0016177c2d881b3196a16a4c2e403f8012418c03d803520be002c25d803f02863a540028f730a0e0ef400d843908ce0374830405da86a4f1201fc03520be002c2d8800920c600147b9807f0a3200fc74a805d00c241842178435079a02549e6910f0a0e06947f1859b0afa346c69540618a3e002a02ec467012500fe005803f00c20172049c51f20c1018621c80051ee6460c0308f9c80bb00d402e809280c3002483181a530460182049ce9520be002c0d980051ee6006c0a985df0a0e115c50991bf141d01fe03f8f9d0136416c349906b054e024a04dc299012706ac82e407f81360024831803520be0ef40028f73007a002c25d807b003602dcbbd924f0f0a202c01f8e95056a3ca403f809320b60a5482c824d050a33b2049c0410012418c123903503ae41649a7848508f501fe0028f73016e002483184bb003610e4233807f20c100fe88c875b04b100d605a8f9d000a3dcc00580a12ef61e1c3ce801b007e024c0de85db006a10e40049063056a3ca425184da807f002c05a8f9d014200147b980b70012418c25d807b00362004a2780a3007d028628c852b014102d601a80b51d2e3a5205ac00920c6002c25d80051ee6177c05a80c919863f8a064c773008e00d421c8dfb0192043c83083c330ce447c014914f0a665f4c3bd410f948600d205ac5190a3e0286c339060807f3ca482d82b9240500d601a8dfb094600147b9800b0bbe006474a8469006f39ac9014035836600147b9800b0bbe006474a8773029a06940c84019805e3bfa005c1b30012418c0028f7320ce002c25c84b120c2419401a80191d2a00bc01f8755235a00dc82f8463252e0f0c7ce81d32ef500de0d990670012418c00584b920c212c48328035000a3dcc00c8e95005e00fc3ab87f50a0e0ef41f184771f2200da00cc1b320ce0024831800b097241842589065000a119c00c905f035a02560028f730a0e06cc004906300363e740a680b7279e071c7944035800a10e474b8e95003200b60dd905e803302543b9400ba0ce06cc0058e971d2a0064832801701423ca200cc00b1d2e3a5421c90670366001400c828920bd00660dd800b803241ac087905d20ce0024831807b000a3dcc0058e95005e) (ReplayFast.packedGroup 6 0x4cbc5ad8b11007a040c595828914de2d6475e825285132c441c193732c864ab409c428396de19e453741e183c229bc33c8b6f050324c47b7427da5ba33b47b741e194de07841294259a5ba5cd2129c67916dd087e34695b883c31bdc0f09007168d078633d8a6e838f13bc81e414d8d8a181c603913516f904e609c814d2572083c10f8a98827304e40f082530016071c2a590cb185507860f08a990cf2087c61d41e1822e30f436786f910da1f24421825301d62c6c12c81f305c61a9c15f81e118761b14104821b0c0e3e1c19d425981d62c6c129800b038e096426a88190f925c7c9fa80d507ae459212ccc1725721eaa129c0eb163645bc61f825304b230ec13e886d0caa19e454c82b903e64c743d8427d822e549c8f58c3d2cb2310212cc1c722de30fc08b80eb163656bcc8c8c3d03e61b3c3e04253838e094c96e8c3a84a703540e387610f61087e0e3867b0b0e305a0f0c1c70c4a19dc1eb956b182d071e0f081c72e4e30fa0f0c1c700163024997856313e1074e2d5860a838f071c61f8c0903a627c42ab954f1855074e0e3932f187d071e604856d0aaa27c48a78c2a829b30ec3d8814d13122fec39a80eb16362e348698c41030e2a640fd8d5a830f1cd436190f6829b02cc61f4143aa564ae2050c0a11f6d04e68b78c3e826f3ccc7b241339b3e38cc2208e2e81eb26bc53980db15bd037661889f702062e4a052c0a5151501fe33b89e880c303ac01e405d85ba561201ec0f501ba00f44e28045026601fc01e89c5008a04cc09b86c50e6a1b9430491090c0e3b7ca5594432b021a7ca64974c807b00f402e814c807b04cc01e80611391037607a80dd1cae01140a140dd9376272401e89c5257219ec06e40f5827226ec0c380f5139200f496e89c481eb26ec17380f48273071c8258138838f272401e9597138906ee34386f48273061c4dd81bb0272270a0ddc5ab008a135c4e2803d1392414c0d1985a830f121409c89c3008a395a09cc13916d9050eaa7813280ff050c4e2807f026e5cd20a1c03d0285053609b814d0b564f820a6c03d13921cd4361871106f2392a09cc137137204e40a1d54f139104f62d28d26827300f42b389c5008a270a09bd54f139200f44e2804525ba5722099c9bd1ca626fa07ac6771389017601e9327139100f6725803d139601fc72a403dabce26dc02e803d10fe47b407a85b1036627042da89c32032395201ec659007903d6af386f7136e017407a887f0cfa16c4b398e54823f0e3c1d7410fa74213c4987817b30a500f601e89c681eb27244db805d21cd03761078996819f03ac59e40cbaea618aa064d09d08963ad2063c6d527d101160e28607008a0d0c26b9019252209fc80340458b521cec95c86c50e220114bbb8938808b0114303862924460d5cc7c93c7035e069ca3840458c0e0114063862909b2014c9e381a10b3a06bca1540c7808a181c39d92b90c520d5cc7c85a512ba5144c078693034217ea022c607257219d413e8045257102d6176980e81635d549c240ad953a2c2c1bf8aae814f1c44359835c814b2c545f440a38b4664bc35983992fed0286c2180cd0195026e9e781e6812b181c1d48209043605c424080288127138473c408189e213fcaa695070f790186030916f136501fe18c807f21a6272203fc0b3138a1a24afb9291020a43ec93d406189ae169c03089cb1c9e17da030d327137e1b7c90c82a929d219f400b82bd136d01761bd838306fe26cc86b89b4807b183495f803d0c5627140598e54807b18343439363138615444df96012ba900e635d86270a2900de2d783790116345c14840358d9e21143224021804e008410f402f855219f49f4401b9d8e3b3c815400b805e00d40178037005e1cd40058d1d0df600ba005c00b15b20de407582fd073e00bc28c803921a6584c69a801b29a2454cc5b40398e6a00ba01bd16f178d00be0178d2f0016105456c402f9a660064059867719d500b61bf963e803334cc00c8c71005a0c6469a402d822e00b4611936906fe2fb4b1f91eb10ee1fbc1d189550016130c4ab8cb2805b002ca038ad8803300641c48c228033002c56c80192a5234c200ccd330d9e045c37c886d005e1f743e4800b15b20b0c8ee81f330ae095c1a6837b075d002e0168bc7001631c46078d31006e34ccaf38d2f0c0e006201bc00b006b2624638400b801600b45e3826b0cf219ec6978ceb006a34cc95c873521a649ecb978d3509321b6434f82a9006d00d633d8ceb0cf234bc005802d178e1bdc3698037055200d4a3e8d34806f2f1c611837d31020e8c43782570fce3dbcc0790e51a6a19f45c5400b801600d469a872f0d1219e433d8d2f19d6181c34b92ed093218a201ac0eb16a200b46998bc70cf234bc30392b9003207cc69895730d0e622c33d803519d5002e0168bc701d62d448698d350cf2002c69792b918a605ba016d16f005a308c27d8d35005a308c33c8d2f0cf633ac01b8d33022e09aca5a976f2ba6534201bc6791a5e181c33d8ceb068600b4611826b0cfa603c13383972e6900d615498650c5100b68b78d33005a00be0758b50805b045c1a4826b058619e469786f11a621b3c37c886d0f92142200dc85d0d6a52ac69786e7178e03ac5a88d3518e23e2433e94ed1106222433b87c90fde61d4675401981d62d4431581f3061e197465a867b0686)) (q (ReplayFast.packedGroup 6 0x266c8f5886d10321f2403f808113d6104c1eb83dd27ea13540304413a2ca103606a971e810327dc203807f02de27e433c899b06f247ac43590e512ba020409c89ef313619f4ab183b8880f196432f89f521960182200c6a507cf045c37c416f891a0cbc0b783e5808a27ca1f1d13702850cbe1b489f682df27dc60f8679202a266a017c0612f9e05bc39b9327134a47ec4d684350cb6107485692eb22de0d0401790d3136100be4ce8999134a1b6c1c1802f09ae1db20b7c5a70ed9018603081d90c0e52ac4cf816f008a1e9c1a5885f141905be03081d902de0a76197927b181e0af41a091810ee6278a0b7c06103b2434c50d873513f603ac8b7803d13a20f8c33e816f05110186c65806113f60a74af38a18853b018442e89fa80c303acc65829d00c2286430b85c7143609ac1f289e7306a0dacb0443e5807a225444982c306fe4af48ee96db0f961f1c12b8295015e4394bb68a17244a4d3214ec06114320e7c30b85c71436224c0f980eb007a07ec0fb899f26d63e248b789e7054219f44e882c30db25a7c14e93e9015e4354b74406187ce0f9403086170b8e286c8f588770fde07cc33c899f26d6279c1f4d36923ee3a94a7143e78dee185c08b865903a2285c75398ca87cb185c2e38a1b23d621b43e480eb007a19e49bd899f05c6279c132885287c71b641608eb129da005c0f98885055218bc3ea8fdf04210f8623f86ff25cd0f3e173884e86730db42d684f125ca05a45f783392c2d0f360db87c4877f1b4caff43bd86f23a2a1dcc5ad21dd0ed61b68a2a875f185477643ad97de3baa003c457000d08d63088234874f0cc477d432d865a3ec21cbc4391a210e26bda8f9886af14e41e742ed88725012166c4e1103a5e6a153c1d9126607645d997350e6a56043628edf2572105413f927b13c207cc6768e8f1cfe2e54c078baf235e19f436a93c129b62e0a116c0d52025076611681d918aa0a9c39c8ca8845b33740ec8c55045a32dc2b28acf142907661168cb703b2302c66f82cd175a0b4c1ab8bef05da33341c48cdd070e0db4b364389859a5fc21c3c11723d50bb62d881d918162fbc20392cd19a50b3615382ed059a16c49668ca885db0a9c0ec8c0b19a60b342038bef19510b3666f82a7157a4fac13c80eb2c762ce2116c1d91816337c36382cd18aa0e1c5d6835706da5ddc1768ee319a661ec66e8551045a28421c3c38722de33721c3c1d918160b3462a8cdf126a24dc366811723d621ac43a887721ca20f43f78357090a2fbc666838719a6626c203867d0e36519c1bd83a703660db46b19144870f0764605835d8d8e5dda1abc2a719510b3615381d91816566c65442a7854e31540ec82cd18150bb6bbb82ed19a50b3615d945f225e012cac186b30d7a57041d4847d1cd65fa2153c1d9181643240ec8c0b054e337c5d686bd059a4aec59c867d31ea3ac219dd465062f1acc86442dd894a0a4a153d16f03b2302c1698cdd2b8e0a9a0ecc2dd06765fc419d86c303b231541b982bd06820ed496841d999be0e1436c82c3126a0c5c38c948f09860d5c3e387c90fa247343f4830321ba47dcb9981d9052e09c49ad435786760c5c1ab8a1519be523c8a3964501aa32dc2d68913010616f49d88ccc862f337c17e8349110622243e487dd0fde5bdc86e91f703e65b2418b435799be523c2d8899319a647f4aa7808286770d240e8833b2b7a315219dccdf19ba1b341a481d1022e1be443b87ef10da1f749bd81f306fe538c8fb8ba9062f095c154951d157900be96b802f0d3d0bb666f85b7010616c496f840685bb03ac59c42a7822e337c1b590e717da19f41538cd32dfa1abc95d42a78b62154420392df01050a2605a92b883c30a7c5b9825303c21054af38b6e84a7094c5b882a723f62dcc8c6811704a62dc414491fb16e607847538139165633845ba42a78512094c5b8868703c20ab45b780b31f122dca144cb4703c2094c5b882ad0511094e12982a7022e45bc5b942a783c25e1412981e1054e0ad45b982dd16de196c15c8b372e9e63a216ec2b516e6078415bc20f2c510ad60f0865904ca0ada153cb75165604e415382b4856f547c5b742b5962253b444287d511061f7486e86dd03c209ac00b97dd2d3e02bca0c429da9da220c3ee924521ba22143ea8383002e5f74b4f8305015e097405e829d0f6a16fcc6f42a78272590c5958b1116ea1b7412981e111c6239433f86810c720e0c13597dd1f661f543f591c923ed094e3188b2b03c209ac471825316ea1b5414f8b7316fe21b443588770fba43943e887ef054e2c44a76948f0cfa19fc2d882b502725ccc8fb90dd2fba02bc14e42b583c20994a3d92bb16de1aec05992e505e90a9e318829f04a62dcc5bf88770fde2dd436a8b2b03c209ac47188e5054e58fc95983a30cfe1a048e442a783c20dec86b9758853f0a7c39a86fb166e2d6c2ab932f13850a7e997829f05ce412cad3429faa9e2d6c729800a84a7434c12942898cee2dba129c1e104a62d1c33b841516dd0a0e15f86c084a72dcc0f097b516de0c6405941e18506181c12981e116e61cd4144829f2886442214fd27b05621a7a144c2832572094c676926084a707845b987350df6434c4c481e116e64cbc01e916f16222d6c5ba873516560e0c1298b652a0a590c2a681390622002a129c1e116e61b0c39a8b7522de) (q (ReplayFast.packedGroup 6 0x265426084cb114e133448a84cf12da0cb448086d90e2e5efc1bd882d09c2598c0e584d13056004c00888cf0cf2142430188548a13026404b868289a312d4257898900ee01ec4bc80e312be4a9c4ca84cb114e133448a84cf12da0cb4480882d09c2598c418888709821b6438b867d2f7e0dec2ff898d200202d2267c4af1312038c2a3895e899b01ec03b84b5131225e4071895f254e20cc3f184c7a90a12ca260c07b00ee12d4257898912f2038c4af92a710661f8c2d885b30b6a25b44ca95bb01d62454a4288ea81c7262426084b5095e262426588a701c623ac4bc807700f6131a265c4af096a26244bc807700f603ac475855f12be601c4ca84c78b0620cc3f1948526e22452260d807132912fe97c9484896b262425a44b980f601d47ab8f2e888705a42d1837327661acc22144b59f96263433c88cf1eb619dc4a644b381d623aa258c91517de253433b9487131912be4c48984893b0564c07425d8cee19e4059825d091a2acc2b38aca84bb124c24680b30c2e1bdc1de92d52442493424e825d03a1127624e907930523b9224ed58f034e59f212ec49301660ef496a83d70ace09721dec4f509e213cc23b83bd00510976af384930cbe02cc30b80c92b7e1be4436884319ee318c24e85ff04ba1894c7a9040893b124c05980fb1a15124e24680b30926002c33b8561194d124e2ae8492892b2c6453487bf1689124e24680b30cee159c650449181d62c92246c6770926124424680b30cf22b2c67b8cb10ab2288a249c6770922123405986790aa2124a12ed52710d61f44872886d0cb217fc36780b30cf2097453e8bb922923e6c3978bc084bb1f741be90dd248a5f747d687b704ba13943ca987089272b1c658856b143d124633b848d0166339a246c6772bce02cc33c848d18c62a8c0e3855d18b9123624680b30cf21244249914f019216b495489a115a629f44898a6901aa273a249c491091a02cc33c90cb092615746794493816661442ae8cef176a1964a93838310da21fc3ee85b10b6a33a42d187bf101a5fb46084491891a02cc68790cb01662ee41c186791286251468586592a4e21fc873887709861a043f783a3239247b2247d5c106c5122e1b684f107aa05a4263896b2b810ce619c930e88f716bc08584af010e1a12238d5c12e6d10ee876802a87cb1b1c1a543cf807a479403f42a787ca07820f1c2a716790326a1c84ef25aa0de40e385ad229e10ec4b5807301d2017480a82d50d8e62a416b914902da0de43de83cf03a20e74238958500520324899911f03c511c61e283c30cde1a3c75c43cf8f7a122c238405dac8216b448982d509de1b94b5d83c301d245641bc843b12d6071c363802908e242249af829100ba503c1e7443b857250e4074847b02f603e48a785ad038e0b541bc8487051e0a4cc01873b0e6a62a40b6848f305200a41e582650d0a074426d97cd0875123ea1c817b06f2121c23d82d530061cd40e3914f02da622c11b96ae88f71cf415d847a83c7078cb23448b878a0ea2243d201052511ee0ce9894838f49cc0e38e6f08ed11e633b8d6888ef009c30a826308e511c601495c1314d0b5e39e914885ab119416a82d708e21bcc277802908ee0f0c08e854088ef453c075846505ae50e423884ef27a111c6a1c804908e111ce241867488e30de476e4465a8721bcc07484ef0d8e03e4b9b444192ca11021f9c6c507e6189c7c3445b9b6a1c420c5c18b26c9113e78585251eb1110e1c5835e888339a409a8f8c809b10440268292885f00f45c3807e884b13dc241441fa2425ac47664413b21e4ea2203c1a129ad03260e88e8501910fbe0ec85672b1a07621f2d1e502710da607581e0863b1cc42e7831d0bed0d1e019946e865f1cd4a9241c38e6a43da0ddd1dd027105be98a81a72bbd0536160919d228d02d639e814c80ff03ac01e816f027202d44fc807f01021cd489d86e50dce27b44e685b7058206ec4f282a1073a58ec9f5987b156e430c0f982a90bc608842a78547222e093c860806113d611a4abf41bb931202020b7c081131203ac4f2808102de02d44fc803d008a27cc26c916f203627342d895712c7607ec4cd416f87ca19e40178080816b434c040407f810201fc05a89f280ff020439a86fb00fe06ec030407f810205bc825807e82df05bc4f989eb0102070c4f681bb00c20a742a38138853b488c26c87032d3a092c82241bb810210e432d81bb13e9070eaa7808082df020405ad16f01d600f44e692b903e6020439a90d3053a02d44fc963d13c905b60758346810302044f689f702da0114197416d810227dc1b489f30386101c43590e5010227b40b789f913ee19e44cd807f02da27bcadb867d299d070e04089ed13ee070c4f986590cbe27d403096ed065f154409c41c381020114197408182de27dc04089f303860fbc08b804508261a1c4fa865d00c24b744bb43ef87de02044f9816f2e690fbe203886b21ca02044f989f703864ae4362816f13f21b3402281390c0e4b7493d80cb13d60fbc04989ef275a104c33e871906f6014c20a972e88270a24976873d073a014a203c16f13f247ac4fb41c3810227cc4fb860703860d0c030865d13ea0ab4a7741c3810227cc303840713d605bc4fc89f723d6104c09c8093038627ba209c08107c9101e040885f13e5020607589f7080e05bc4fc803d0cf2) (ReplayFast.packedGroup 6 0x59486286e70d8601ec03a807920fa3cdc9dc9761030205ec0ba9081009605dc0efc087090505de03c86c305a61b9c03d907d27720ebc014404b80f23dd436182d30dce01ec83e93b900ea3cdc025844f005205dc0ef8987053e25cc2de89672f06244c44f818781b6002a0bcd009004d04de490802716c6246c2af88911fe6151c48e402782f2009c199807700f601d47a481371ff105fe1998ff882f3009c0c3807700f601d41ce817902fe245c477838303dd05fe0c3802702f20e74361807700f601d4185890306fa3fec7a8817f03024b02185c187004e05e41ce807700f601d41bf81ef9ff604dc7a8418d83024baa0bcc07700f62414495892111e20e148ec87e10fc620c4444858322ba47f448f85b12e2a2472013c077004e16c40bc916f031a241447891d923ea47ca0c6c0eb22de05e401385b100ee01e40c688d50716234a0c6c05d004e16c40bc916f031a061c1ce81a900ee07bc09c88ef070661ec7fb81b7068a223a0f7c07700f25c3ca5e86d50db207cc0fd8323281e23f20c6c07700f20e344574179830e009c0d4898722de245c49586c300ee01d41ce890306fa3c5c39a81891fa606dc4548077068a3fda013c18d026e009a0bbce4520fd009e0c6802702f201d403c8177096a07bc18544b587060e14482430b91e20dfc47741ef80ea01e40f74179830e04dc48b892b00ea01e40d38f3906fa07bc4814137830204da0bbc1a71e7104de0bf92ea804f19aca9c813700ba19ac0c680750982009c7b14137831a05dc25a817900ba01d4013d1fb064619ac8768269004e058c24184d5086204dc31c86371e5905e6335953882ef063403a8187061619ac25a81770bbe3c8a0bbc17902ee4baa25ac05d0cd6132a0c6c18d0cd612d2265d5390983627c22744b5831a0174876807700ea54e4134801f23f60c8c2278f111e3e18e478e444f89360232194d2650c72399a0c6c07700f2458c7f68329096a3facc07805d0d861cd40c6844e896b126c17a86710b46508a0c6d16300ee01e40c6444fa7ce231a194c07700f23fb439a867d22c6061c361807700f206247e785df061701dc03c8921130e04e4a4c86d523f60c8a0c6c5e103123f3a0c3c1870d1255120c3c6e1234a061c18583290e4601e403b8ff1031a19c403b80790c1a0c8c3308fe70c6e3fba0c6c32922c61cb4361800f00ee01e42e893c91fca062417a8fcf0b5e1c4424d818d1fd63d147b643298cd606bc8a0430b83520c2a0f7c3331e6d061e39686c3030e0ca402e81ef00f601dc227872d030e1b0c047800f0e463ffc0c48fd520ee06ac7c0444f8dc24692194c17f03021c420c3cf19014606a4a5140a3834e3c6202ec0a30a26017478c830b2a9e028c03a807b00ba132c78c81a71ea2069478485131ebe148c260405d8a26132ca5c80a300ba458c0c3830b834e528a0c3c37922c601d403c81a71e72582403c807522c606947808f3f2252133c79d852b0981017628984cb2972028c03a866b2a8a061c37286e70dc60e74191866121b6017425a81a5089d01762899545099652e4051807700f601d478d8f1f1e2e145c38a805d1256245c4bd896106fa4a9c48188330fc63c54a42832911d9061e33581870615113e299852e8617144caa284cb2972028c36180752e8644a4b38830b034a069c267852f0982113c299c4c100ea145c7ae852b1e1914be03a8f531e9e3c1c295896712de16d44b1430b8a26551426594b9014601dc03a8f1b1e3e535428b8f1706163c5228bc7150982261c2d9897a8a2752e4051807700ea01e488b81a9034606b40d78f191e265f0c335914126561762286c3331e91132e051826502c2458a260c91d12de0dfc48640a386f21b0c260872d2556028c260872d01d6022c26591490a26143433b89408a1b01dc03d850d254d144e33b893c8a1b143433b88da8a1b20cc3f194850cee2422265c0a309821cb4075807700f61054488897511ce52143f0914910624a9c4ad40a38982022c051984689831304045837900ee01ec39a91492c26143428994870996251448c89410b0616d44188887291e23d416992f0899719dc4bf892525e20b4c2654513929e19dca43898e8a1b0de4b0987352292022c03b807b0a1a245c4bd894f12c24a9c41986770fc6263ca42821911d914361bc96130e6a4524045850d0a26250433b841512e9144e39a807700f6160c2da883310621f8c4438513120a52148f988d7263223c2289c07700f6160c418888710661f8c2da8079261a523c8b788ee8a1b01dc03d8079124225cc09c800b227e4c32284c0eb11ad130639a84c089a31f8ca8d44cf834a44a436186e5284a59c2266c6771231132e03b88fd12b65b5c4ba44c183021b0c87a432daf9e0cb225acf311ec619047ac432d802603ac97d832d115619eca4188da895f4914469432dadc64074196438d915a0e2e36c970e865b0db41c6832d264e0db41c68737071612bc4868557120d12be25f80d52e050cb606d84bf115e0114196438d911619e402288a28717246c44c8951121652143ef87d5209e45b447b432d81b619e425f89108027262400941cb8cf2038e022898c8027004c07588eb01c616a41b9838b122a12fc06a95cc81c71864009c9890996229c266891500260e34a2e4013931212cc03d8077096a12bc4c4897901c6257c9538831110e)))) (q (q (ReplayFast.packedGroup 6 0x1f74051807911ce234c0bb90dd012a2352141c2f501d620ac3ee80a300ee01e447381770d8a181c10d8209290e40cc46a930d11da0d4c376828285eb004c168807b00ee20ac95387dd0f920b7ca42856505c60afc17a89750f7e077a17ac0130dee086c1049487010205fc942973f17ea5cd2168c7dd12b619ec45d80eb11ba5214a43890a853f19e445d41d384ca1efc17a41438026536442f893b0ac22582051c0a30026579c16881430146004c19681d3131e47ac60783230cba0764c75836f114615ac4bf41d385a2074c051807700f203ac47394bd309a24420e9c2d10146004caf381d3131e0a7c195d65906450a7e168801301460cacaf381d3131e23f436981430df20e4c32e939683a7028c168829f03a6220c00995e712ea050c8f58c0f064619740ec930706de19f4c4d897e86570cac196c01302860e1c08b82d10146263c345832c865707cc051801302864eec19542d1853e028c0099181082a4ae4168811724f6303c87d910324060c8ca3084b885a3028cade82d0871b03ac473438b81d6234a1adc07700f6161447c432d8df21b3c191432baa4e0c8a14fc29f2b7a028a14fc0a31f960a7a168c1430026028c15e8c0f28fa0b4214fc0130146579c195814303b223f4369829f0cba303c191432b8286028c009832d070e0cac7e5835a865719e41958391132223421adcf79131d0cb605180132bce3f2c1b78c0f12fe63ac185c56b11450a7e37c80128287028c4368143053e03ac3ee830b2bce004a185c44303bd0a7e0e9886c83df23f4a9d88e683a720ac0e941dfa916239a0bfc82b0fba01dc03d817703be52140bf41df90561f74485948502ed074e00995e70e7a01dc03d8975254e60144ad41438286105400986f7309a02d20a1c86d2b7a050a0e5c8af10561f2403b807b03e60b8c33d86a912121614b97847f121d050e3ee87c900ee01e40758143290a2f0c469414381d623540a188ee82ff4a9c487417780ee01ec0bb41799212074c485417791ba4a9c47040a3802605dc0228925014602cc26640a381d605dc0228925002605e44958679070e22c443683790fba39f49df80a282f3192c0bbc01302f22294492825d0cf222c407588a5124a004ca0392bf02ed05e6490801300ee01e40bc892504ba19e445880eb11ae52f448282d309f61efc95b892b123e0dec2da8bec82f7297423f868f271105e6284801312421bdc03b8079297a24141b68ebf0aba246a0bbc323227a028a0b2c0eb115504de8b091f681c719e40ec40a391ae5214482405d81d62372025c0eb11d9009e33b88fc804b2424a438946803b2fbc7324013803a004c46781cb0049004e00e804b002601dc03a8079011609947728f13262a644a009c01d004a004c494807b00ea245426387e11062009c4bc9329132a0dfc02e894d011611fc0518f5080bb0074012867701c5009e00e807700f64a9c4af80c92da625b2012c01d130a009446780eb11d601744bc813710661f8c01394851229009e00e898500ba25e401288cf06f2009c480807500f20b4c0b289950b6a521c132898d2ec219dc79f808b1299059600e8027120200947ed88ce826f01dc03d92a70b06257c80a899480bb007401288cf0962004c00e892901d623ac01288cf00ee01e4a4284bf297a1f7406a81f30fd255244a6867700b9009600e84b304d600744c28027120200944bc8137122a01dc03d92bf09f60c8c4ca86d50b0616d441888870cf21c5c4c6867d093a4ae209bc07700f204da012c01d00ee01e407588eb004a245409bd4bd03e607ec02ed2b91319009600e8bef0049009e00e84b3003a261401388cf003a017448a801312521efc4bc817b132a5f24c23405d803a004c4948c470097253433b84151319009e009801d125201dc03c8027122a620413c94bc804f0db400e8985002624a403b807b004e2fbc2d7897902f6265402587c7105219e4953898d1d7e257a025d53d27fe2632013c01d004b19ec4a6401d80260cb4013817911020594396801d12e60c444a9855f068a227200ec02702ca1cb4075805d026e00744408d81062205e4025872d02ee0c442af8345004905de47d829f0622002c0ef8345113d0596440801d01d605e409b80270d8605940bb88fb053e05fc3728345113e077c00585ad09de590448994f12d7603a41e1847083bf01dc03d92a7297e59120bbc05d026e05e4075801d1102059401386c30e6a4f040bb817b11a2063633d894e82cb25cc47c88e112f605941608345113a5a6c4e7896301aa036ca1c895282f70e0c0bd417f80ee01ec4c388fb2622259a0bdc07700f6160c8ab97be82ef22b433d88f482eb19e44c7416591f20e0c4bd404b917619ec49e4025911600946c0867b112d009603b888d113a227c44c96d71151007600e86c3004e0b4c3738025277205d40bc804b0cda55e48b48500804b01ec03a850d004e00941b6818c804b01dc03d817f02ca009c16986e702f20db43618025033216bcb384025803a1b0c01382d30dce4ee40bc804b04ce077c014401d804e0db400e8025072a45120bacb63004d05960b2833300ee01ec03a8ff902f63d220b2c0270096099c16986e702f21b0c03b8075277219b4abc95012dc22f940148501009201441998e491e2a3d1c1ad817307623c847b48f4a8097009c02e817901d60ccc169836d06c6) (q (ReplayFast.packedGroup 6 0x9401a80c3009223d4a43802680931f2403d80c3012a54ec01a882b0091025646e953b11ed009603d8035002602540619487004a02cc4ad4025812a030c01a82650f92028c1cf80130dee01d403c94870116009493c816d1e6d05de41580130d461b4c1ad40c3806a000c3e480131fb60e1c1f390df11d90256001801300bb01743ee87c9014601dc061407b806a05940bc807b012a11c434495f680f705e403d807710564a9c28180350f9205fc0bb8fdb2a7623e204ac17902ca00d404a86c50c0e086c1048379251a168c73f87210e3e603c97687a5050a163cb708198812b02540bc932900061f24009802500bb01741f3409582f24ca40b280350f923f6c04a802482f300d40bc87bf02ca072c3ee81ef03be19dc46d9485121107be0b2820f0069072e01a959308e2080c2d086c504360824977903322660f820bcc07b00ee20ac953850300061f24009817712f654ec1c388f882cb140c01a92b902ca01ec03b882b254e00d43ee82f50cee236c221894082cb0224168817e806b00d4075817902ca19ec14f8315045a4ae20bcc1f3257200d414f86770659059600187c9002622aca9d82e3080222b2061c0c3248a52141c540c391aa54ec477405d8fba1f2403b80790d4a0d4c17188d4806b03ac36380030fba004c01a80c32eee01740ef40c38006004c061897f0aa225a48a7830a8187004c02ed52701f60c8a01ac0130dee096413e92b8804b004c12e81ee800703ac02e80350006009445580130dee19e406188e680bb00d4001802501460e7c00980eb3252094c064855111bd012603b807b01921efc46f96d311c100d613d80038fba0b7ca428003006a22bc33c81df03964ae201ac03500060b7c01287dd00ba07cc024941d03bd01260128003006a1f74a42801301660b54486804907ee155448340498fba52142d5882b0f9201dc03d810f22d6012202ec4850fba521400982df0a0620ac3e4884300ee01ec17482e32a76035435386a911de05e408b81df0c4a0f5c08780498b0a243a01ac0030fba521416f89090cf622bc33b841503bd000e012882b0f9201dc03d81650006012402e81f305d20b8c06a86a9261e00d433d85851281030e1b68ebe806b01dc03d803480bb01240018165004a20ac3e492b90b5a45ac061828300b9030e1b6930f02d20f5407c80e92b82585401440498006059401280c325720124141c6790cee22da061c3d703e6030c02480130dee5a0c12c40c380261f2417186a72a76210c33c8625022e22b2024c8cb0cf6251a001c16500260b7c01287c900ea01e400181f32a760124202840307ee48ccb4b82e120f2045c7a04049804a1f2400181f305d203541c082e30d5216ac0b28515261e13d48e980c2800700942d581650f92000c202862f22d6012423f80c3905601dc03d80c2809316ac3e4840522d620ac03b807b215e012498780c380ba19e401ac5851185000e0128273004a0a0c01a85ab0006099cc2740358006099ca87400385821a9c00183930722458c0618029257200d4170439380ee01ec03c8fe90cea030c3de4391893e18bc17080352a1d0b861c8801280070b0435385ab002650bc00182e1093e3f1c01a8391816623f2170c07b00f240fc1708f76800701d403c8f2505c2000a01ac013022e008c7ee8615207658b411083230cfa00d2141c02510d643943e482e501aa50bc14186bb09ea4384b1682670cfa0ebc0518013016623f4a76980b131d0a0e01287c905ca035492a4165814621dc3f787c904ca059498a9197014607cc17482e301aa0afc95b837b074a06cc88841658f7e028c01288770fde1f240b281f322ee1afc15f86bd05ca3bcc66541658f920094009948701920dac41582e30d52017433b893f0aa225744a2405d80ee01ec2c28974804b1f741418165004a24f402e890b2b260e44bda895a80bb521402e4391804a0a0c49e816510ee1fbc4a9805d10561f2403b807b072207cca7c82e2804b0a0c0b288770fde20ac009807700f601d403c92a7004a0e4c1d8847112ea03ac0bf82650166045c0458f4088e307ccac9847104f703ac13d4471ab2611fc3ee87c91086004c16f82e303be02cc35396df022e12da1d8c07b00ee20ac95387dd0761110ea4287bf12110e4e03d807710564a9c3ee8393076325043df8909290a03ac46d439380f601dc41592a705a225d41c880eb02ed0e4600980a305be05fca3c80b285a31f74009807b00ea11fcac980eb03be02cc04581171ec109ee3ee80a300ee01e446a930d248a0d4447688d306f645c2012c1650fba5ed4075861711b652140124165853e4ae40f9831502ca08b63ee807b00ee20ac95380750f7601e40f9827b01d60aa43e4821505a2236c4a09485039608b417442d18c0e004c37b82d0862b0a7c30387bb00261bdc03a8079127a22ec13d82a905a318a4a3e9678853f0b4414f82d10cf2059645b816500f601dc41592a711861f74a428bef115d0b4641587dd014601dc03d807912b6251c9538975075a2fbc4c7930d12210a0e43b87ef0cee0b44141831525720cb633d88ca862b01ec03b882b254e1f743e480a303e619ec46180eb115654eca4282e9115a0c54457428380f601dc41582d1254e1f7417a81f305050bd695c89750f7e03ac0ef4283890a1f743e4828301d60bd4a9d948511fa521c47742f59056) (ReplayFast.packedGroup 6 0x484a0efc00327b5074e00193bc8397000c40041c980061d1a0c9c0030eed027e001809e831b000c3b7417f800620220bcc00323d105de001886882eb000c3a04165800646aa0a1c1650286185c2e38117257e0bec43687c90fba05d40fd817702f20ae49b583790712547412b980123ca4ac406a8155245d05e62b28ab482ef059439d86170b8e03ac0bb9149167d05de4ae86c702ca05d40fd92bf18a216a439d80030d9a43d43b488b3157e2754550417581d605d4090867716625dfc26b875282cb045c0bc867902ee1b1c2d492ef01f605920bcc17702eb1b1c2d492ef0cf205d20bbc12101d64f7408b867902ee0e1c9bd886d0caa036c55a9407180905de09086170b8e32f20a1d2bf03e6050c4ae8679022e05d40b2c6170b8e0bec0b2886c82eb03ac1bc8a6682cb1f248ee876882874afc0f981210c2e171c08b80eb02860bec436867914ce582c55a414384d6519415c8389081638bc7098e1f268e08ec6cf83471c0904f60f092590271041e268925a81872aa4b128aee8147568c5b44099a1a60212044c6791551012e04280890095025e33b8c60812b03acb42408981124e5a047cad70cf234a2044c03701124e5caf78089b08e5a0a042c0891ada0254668808505ce35ac825808e810b34b40428d6b008a02246b68d2d1aca025c5268ff30a8e352a04bc0891ada34b42a6954f1a95022604b8d6b01122bdc37b867b200e341a04bc0890cf22bda044c089082a35aa044c6f7012a33440448d2d0cee64ac6834095812a29342b685690aae35b46b293271a95025604a8d6d068a3fcc3818d4b0a9e359204ac0951ad615842b385551a5a35946a592b922aa08140df40958872185c04a8a4d2da215b42b485571a5a35b46b28d4b2d3a1b9496c813d31ae0fc42184095812e4cbc04a4097812e0cd46b640978ac2159c2aa8d2d1aca352c1d38422812b10e40428d2d0c2e35b433c825d274e2bda042c085011335b4044808f8cee341a044c0890aba3592044c5030e7619e457b887d05720e22042d54f265e352c2a68a4c810301ac6da407b8e0a1c341d9921a80f308fcc1840779d363b4c3208eda80eb1754395405da16618ec8554049a89a097201ac6d9293500966bf93291ae1003e0078a29078e181c01a800f801e0094acb8a58804b0094504873d001e1b1c2d591232125003e0128a092cd20d2c0128a09001e011452c81c9212500960128a29078e181c0128035945219eca5589ae804b00d430383432e6a00d401280378d121cbc144403594b200d453097c9212500d6012807f06fe2964075803d1aea424a012c36d004e296401282652125009e2d793ff1af50096ab496ee8027035401b401186da05a41ea86070196301c247400f808a4bca001c013000621b400783e70d9e0c8c008821f00220094009800310da003c1f386cf06461b441c3896f02860632008c0250026000c436800f070e00440ba40258026000c436800f07ce1b3c19186d1070e009446888bf0b96231c2ae856b0ace22ec445907b11690096009800310da003c1f386cf06464634009800310da003c1f386cf06461b441c3896f05aa25842b090d912750046009800f000621b41f386cf0655003e0078027001e004c02288fb0ace157447992dd11ed003e001888310da1fa43e9801301460e7c37b800f01321b4c37c8035070653b4a47867d0b62004431886390092578c180927b25da603c29190db000a05b409081070f1a20ec9c881b30bbe170c012857921f617ca012c025002603ac15a40118006028c3f487d30022003c04c80970d0621543c387a904520c0429187db020d0126009800310da1b4c37c87d32a4e18e4af1838c806b004c001886d0da61be401a83232a4e1974024898f272e012ea3e82b92d05012601294870096012446888b525465a0a025c04b01d64a44b4184d511b1012695c81f30c0e01d403c82c1032619ec154947d12760d0c4a740358c1a0094753976d2cb2234433c8c07131d009600980a3004a00d4001886d122e1fa402483a306f61cbc344918705120c8ca93891080930aa4a3e4035814601e401a988105520124a3e804a809301e4051803521ba1f7c89b80133102000c43686d30fa65f740478011012e0124a93953d224d012603c80a3006a43743ef83e331020aa4a3e898e806b03ac469807900ee52f40f992b9004f0b8447e867711e90096012802700ee01e405180130d9a526433e800311064fcc3f491f72e660aa42ef934511f5009e03b80790146004c3669499000621b43e980110132025cbee9881065247aa012c0031106028c477948f0b6253b433e8013004e09740128910804f000c44180a311de523c2d894ed0cfa21b400991eb004a244432f94e7120d009630392ed301e49ec06583d329c2004c37b93991cfe242c87d855d0aca04e4b7c8080800703ac01a8003002600940f98165004e01247ed838707ce0b4c4b086d108ca25ba024c02503e600d40138ee528be059404487bf010a05dcc2380a30f7e11dc154836b04ca074c33e90c70d7a0ea484c88f7002e2582013c7dd014601dc0138049095e2352024c027004a07cc0b280350fba1f240099485121623bc8a380d52572077c05983bd2d25009e01281f302ca00d400187dd00260e1c1f386d1004e521448b90151215009e46e82d511bd0096001801300ba))) (q (ReplayFast.packedGroup 6 0x335c2da98f52c750cee1c4833b03c7078c16881d083c70b440ec98bf03c62b042e38ce5068e0de466b8c0d01d62cf42d7808b1a7a316439e82bb1d0e121c030855f077232ea1a3c347195a171c1c5853118b203ac59e81e3158235d4606438b81d62cf40f18ac1181a0d6c6678371057644549c58cbb2526207c0e7c1cf07b1078e071838b05fa03ac135861703c50e2e13581d105025cd21adc35b07132b0416880e283c70a040f1435b86b632b42d1837931520d1a1adc35b070f0a242e3435b9eb631645f78c0d0b4233940758b3d06a70de469e43478cee0762077c1d901de5ddc12e4335ac4219ec11342d985b25852196c075130508d62b082348653169c18ec4d706390c8e075935280eb01d40228075065a0d1c19487310dda1bac05983350aca0c8c51f4335868e152c194432d868e0ca437583350a960cb41a9867919710d4e2a5833c868f01d4022868900ea539c1a383290a92171a1a3c6e10dd601d46ab86772f3a33f219ac04500e90ca603a8045065a1b843748329073601d49948d2b0dda2f343758d2301d62d5c69c85ff2abe1f1caa1432d80ea1cc4356832a86530ca403a87310d5a2b14195c5a921e90ca637680750e621bac0599341064754bc0e6884085cf02bc1014283855207cc58340758dd61bb403a84930512453203ac6e10dd60b9c37486ed294228dcc758323050601c439786b50d12602ca3e81052546095c1548661310211bc5cb93c7073201d2191c0cb0a8e320a18ac02108250b9e37586e1294228dc35a82e71ae218ac1a18ebd2956625cb8642e785ce1b8437594a109aa0bae33b822685cf1bac37094a10dd2096c822422799ce089a026d56f00990ade6d493fc82d7301c5be4077997e01da069c0d30e6a20bc122910880bb017400240d38e6a20bc10a9581314a034caa7932f008a400a069c73521a620bc10a910913124cbc8b782b724160b9c75e831502d6034c0ac82ea81a71cd489d82b70d721adc41782152a9e4cbc8b796f301a50c5615b830b873a014cb9742fb8cfa2ff217ac85905aa576a0ddc1bb03c10bbe80a828085c30bbc6aa82e1041e0bd20b8c60702e20994930932d124d0bd617792b91aa90bbe17782f5073601b443687c901d62d7c17082b90cee33ec98e808b03e647748978c2e85eb45bc177d5fd05de357417a825d0736588c17042f585de357417082fb05ea33ea17dd62301660e6a177cbd705f632040758b5f05c20bbc6a7830b19f602cc2d3839b0d861cdc9658c47185d0c2e17a8d4e83bf53b4a4784c307060b043f787cf0ea20e8c1d2953b226202bc0ef42ef97ae57f40758b5f05de0bec64082e1110622243e487ef30e90bbe17d8c8107063e5cbdf8d4685c32ba41858ae905c20c545208ae901d62d7c17d8c81008a45bc6a782ef17ad0c56574932f05c30b841cd430b8cf2355217dc98907360becaf38d5485f70e6c170841515d10bd633b80451aa90bbe16082f505c60b94a9e964503e603546aa8d21285e0bba17ac1b70f921fa42b593910736434c6ae42e185c20bbe33d8cfa85c31bdc1358281200d0b461449734856b39b461b429f86da45120f4d0c30bbe40aa065c2b518e6032c0f4829f18ee0c6412e42b581960a2620a8280819707a40658c7518f20a7c63b8289154a556c30382b501d64ae4ac082150c522c94168865d189e0fe433d8c5c85a307cc6378607001647ac1878e792f0e2e641f995d0856b0ad4144955b25725cbc23f9786856b0a245f7978685130ae414f8c7703d20ad4aed841518e60a2412e81f304a90ad614f8c7703d264d214fc1e900164cbc8b389fd0dca154c6364289851207a412e8c770e6a1b0c33c8677154a43dc62e4289851245bc63b42898c2e556c036867710da21ac62e87c921ca0a245fb91dd09210a260f4800b019631d427d90d717de31e41bd93fd18dd07a60228c7303d255c415c8677071231720f4c0452ab5032e065804518e65564065873b05724e12065c00b2eda622c30691fb18ee0a247538267154a19e463986c507a6032c37781e88513622c3438c77051231cc9cf97550d361264156978685134afc12e428385de2f6213ecaa71fb62fe211ac567001508ce8fc811480db08cc08b83e70d9e1b448f5806d257e3572036c23300da01141f386cf022e47ac1418d7d04fa08d2141c23300da045c8f596ed31160a0c65e8289053e520c212429f962e622cbca92e328ee44a2144c4f907965e52141c6c709de16949709155241e42541e8427d80da1364119811707ce1b3c8f585cd023a4814616853d0856640a11ac3e70d9e045c8f58ce30ac219e469f82d5161108ce325806d8632045c03683e70d9e1b4436591eb222659ec9bc8d5d258a1a1c76596ab2a9501b608b91eb2c4e01b416a823510be08cc2b38aff0cf6343a119d627046a01b41f386cf022e47ac1198d770ad609f2119c1172c4e01b411a885f05aa47ac11994a884fb297c0798ce2846b01b416a811707ce1b3c8f581150ace08d48b98b090cf235f211acb3303b104562548d7280db045c1f386cf0d9647ac37b95e9076e557408a8233085643f411a94dd242a1ac40d194df00da5484b84846f09aa46ea13dd2291849094e8b78a910ac22a72001c003249d08ee00189d4845b000c91b421f8006593210dc0030e65082600187448407000c3a141ef8006) (q (ReplayFast.packedGroup 6 0x8546e586310c4648c46e4409d8062019c3aa91a3013a37747028dd1015246d431082158d8a1b0c621837d192d08166ca8e271bc637c4904875d10a2050e3108664823b1b1c36286b30e1a1b0c08e97611d22389c6f886212bd50476359870d0d8638946ce8e031bea3a4401881d506be019c0d287551b9a468c0844113803e1ab438286b10b621ca42a180ff8d8a1b0c08e40a7857a007c38586c50d5a1c1436186b101fe068420381a3033a165408e80a681ff0af403880ff0225029e36286b30e1a1b0c70a8e1d2ec2029a08ecd4904ba013a089d7171c2a1b1435686b30e1a1c14361872902a206941af80a681ff01c4c8540a5814a371203cc4511c2d007e00f86ad00f2007c36286ad0e0a1b1c70f90cb311660c4c5a80610482364c22c8e1701c7126420540a79d22097455840a59b2604a46f0401f814e007c363824b01c60294089811d008603fa08ece1f023a050c038968c82871b1c36286c31945047635686b13095044e36398cf0925029600f80a70496038c12386c307360ae438586c50d8637bc0028e1f00b218e471086931c36029411281131b8a0bfc70a81af034238746f0942b0436178432d8d708227146436380430101038e35686b32e79029e15e8113003e1b0c053800f01c607cc128921b023a007c35986ad057a044c36180a7001e038c0f9825124360c8435897b281c70ae435686b301c6486c1228d8d023a36fc19081290342376a071c5190d8a1b1c36482512cb64cd404040a7803e044c15e81430d8e0cb436182b90e161b14357870d0e0a1b240f6811702da0944010965b266a056473795cd08e6029c07141ed9bee091470f4143803e044c15e86b30d6207cc128921b0bae1e0a089c2bd02861a4c0f684d50d5e1ab435881130a7e15042e98427279507b60a18693003e018409081ed1c0a367c71e82a5040a084622b8e2e840b1b14363840b0932128c71b8dad097a405a0f6c0610d8a1abc363845503da102c24c866e83db01843578d97089a38a424b866e8287050c15497cb0d8608441cd80092c3e19f410a81ed00c2196c10242158d8a1b0c64b8be9002e35fa108c6c50d861b1c902849303da328a102d36f1b3e38e488084531c5d07b608985190d8a1ab4359870d0d861b1c35884392d7e4b4c29f98d1294a648c0d781a92ec23a146eb8d951b8e09847b541d988be38aa0e8c05123fd050e00f86b32c05007e120801e81ff1c2c38693d4803f08fc00f81d1046d007e28c81430046007c36386c901fe02020e8c6b30d621e0c08e81af2611050ec68979081c73a1470a406181c60182077c5b5028502ee1c187d30fd2220c89891430746523ca7682a5015e17041164061817647ec03040bb81762ebc1028c5701de07641c380eb167619e455f80bb19c6018433b8cab06ce07b2071d16f00c102ee071837901760e1c0e881d900c24bac33b85af195d08164c4806083a3105407140bb80c2034c0ec873501c61b0c0758f8922de19f40e890f70cee24b405d8b3083a3038c03081d105720cbc0f987350d860814965912f094a39aa102c06101c621748b78b9501d62c847c4867d070e2fccb1c934c83a3018406981d901c618c40e8885d03da60320e8c1d100c2034c0ec80e30c623e248b7867d0cee07b449680bb81762e920f6c06122de3e2415c81ed0e1e081414690db0cd609342568345042108168b782b9065e1cd4143849b0cea1ad430a9153046e621a0f6c2b9065e0b7497541d180c2034c0ec873501c61b0c075867721ee2cc20a1c4e126cd038e03080d303b20e1c59981d903a2050c03080e3116632a439a916f04fe29ec05d867d0d3253a4b3982a91576530c55c40bb87060b0436a85ff269a3ac44418885111207f40fb86210f9221843ea883f0fde190c8a380bb2e720e941e081230a52000a0e8c0eb2efd050e03089891542038c077c0d300c1033e9b481b30409018616881d9019e01840e880ef062e02cc65440938d9a01b443590e510da1f2408b91dd27e6538c016823b03ee1ee2030c0cf05a2038c2e3814300c207b404982152bc2045caed95e919c25c9a10ad503019d024e2d780cf00da045c39e90f121e60dcc388809305763a1c1f2409395862ad455d953501262ae20f6d381019e07640f1811703da085419dc08b06f21b1c2d7833b077249dc243433bab3a0804a2b42cd81e25f6210ac0eb03b2171c06788b314ce2b0c55f94ad15421b3411d41e385a60e54041c36d2d31018616880e303b20184a0398fe80c3033c16881d900c2050c036886b21ca21b43e480eb19520b54041873f077a035407c92d5054e561c33b8a0b281a51d2030c0cf05a2050c036886b21ca0764654867728ea329c650856500c2078cc0090d71d4e1efc1bd8cab27fa32920f1c0cf0d9a24b40758b31257e2b3c655823b1899050e036886d01d607640a185a900c207340f18ca906f20ae488a94071c860764c0087dd0f924dfcc06820586fe40920f1c1d90286316c03041cf8b5e206c2018215040a46e48e940cf819e078c0e78ac109f65cd407141cf819e501c0f140cf819e0e245d882d10b8e339436c835b199e0b7c160833b068e32ec56780612526157c16681cf19ad0e261c482d103b2078c2ff8ea707350d1e19d873d03c60e241b582d11dce076219dcbb105a2171c6728c590712078c1ad8ccf0676) (ReplayFast.packedGroup 6 0x1ca4358853f09aa136421c8055000a1b1436186c7006604946e78e130a4604b4018822701560a641ef80631a4a002c3aa85b902fd049603e846300f2047435686b10a7e135426c80050d8a1b0c36381251b86148c018822707be348c08b825c824b0144019807d08c601e408e87050d5a1ca4358853f000a1a6426a84d908721c2c36286c70d9202ac14c91d703de09ac25d8687062a19846f985930c46013a08ec6ad0d6214fc36384d90d8a1b0c7168e3b014b187c0184079800a01f42318051035601e47088e2d1c76389494f875d0e92218c0cf8de880f301f40288705014a1ab43948079033e378a03cc07d00a2029408e8079033e37aa03cc051000a1c1403e869909aa136421c800700f2067c6ef4079806604040558299253e07bc3ae84bb10a21a1c092813f00f2379c03585190cc1049636286c30d8e198cc8385b903ca199208ec463033e3792052c463087200140548f691c1e04d40d580691c4661843ae400780a201f400280a51c1604746f0812509b2135409984631c2e001c3ae81ab0e92218c70a41338d8e1b1435686c30d6214ec097c2eb00610496030811d00a21c2c36287050d861b1c2fa845708960f9470b8e1903a2054a08ec19f0149044636186c72942146403540ff8a9201aa052c6ad0d6214fc70e8dc500a201f436186c7014a04b405394a102a2053c21c81831b42462c3aa91ad2a8e05cc6ea40a58d8a1b1c26c84d70816018422b8e1680a301f438586ad0e0a1b0c36386b11b3a02946c3853f0a46029c0358d8501fe528402885f481ff01ac6c280a70d8a1b0c36384d90062364c0a28d8b0bbe3544198825c814b01f405280e3800a364438686c30d8e1b24053851900d63614060962b266a360c1498d8d04ee394417684d900c1029e36186c7146e136480240a59b26367403e870b0e0a1b0c363813f0276362c2fa8d850bbe01ac00585190a3e141ca508d9908c6365a03ec00527e101e603c8145027636f203ccdb1027e36ba028c1451b2501266c686231b2d008603086c7046a638200fc70b0e1a1c14030821128d6007c28c805100d636ea00fc6c50d8e118c8ff4005803e001403080490042047403e946b00f2365c349812e80f301f40a1824b1c36001400f807d049651ac08e807900c101f608e80210092001415c8693014a36647188247024a029a010c0490042090411f8d92804301f4002801f086a01f4010800500c21b1436180e31c020ae41cd865f1601038e07f80490d5e19bc6cf8049003e00143e68d9900c21b143638445040a038c6cd407daaca1abc00f80050f9a19ba024c005003e044400280610092112c7194049800a11840304021800a018400f86c50d5e1ab436386c904d6012401082472ade08e4ada843302650126135801f009201f40ec81ed30ce084c6cb800500c2085622a8d9e8427001400f81ed30ce0184108c461042107b60ec800500c207b4901813382660814a208d98840b10fc2268d9683db36b46d3844d1b05076612581d91b42010422741d98d5e30a20a1c241000a007c35786ad294e10d203ec1d900fa092c70d407d83b2012403e800500c2050c6cd8e31089a38e20ecc04900fa09ac0028061024a64240a1c00531b600147668060824b001400f870b313204943e698db094d04961258e190496001403084451c3d01f60028061003e1c2c36286c71b5601f46d2840b211a12ac6d383c5088e10440238d8280fb001403084511b59012603e800500c2007c38586c50d8e029408e8049014e42342058125025e07646cb412f88b211446cd41258d8a1b1c002870b003e01f4052811d0092029c846840b00c2092c089c4551c2d029e030870b0d8a1b1c718845108be38a40538d9880930014030811300921154714411d814a38cc089c005003e04463e6988b086902960028061089602946cf80ff8496387a053c40b26a21dec0239522814b001422480608093001436286af0d8e102c24c8c2880634534af54005806203fc002824b0092029c6c580a5034a0442052c0050496029c07f8d8b00620124c4480a5022304ac6c340a7806203fc0028049014e0444052812d1b790446385870d1b62065409281a51b79029e01880ff000a04d402440a58e161c3436386c9034a490a024c24b003e01240f68deb1b3e029c2ed941280931b0c0078117057a486a002c0ff0d8600c421c801f0d8a387c6f080051b2602a4052800f2412045c3ad879f009206f42a88a3e814b364c6f0870b0e1a1c1436386c9014a04bc0d2924308b5001670f801f0d5e1ab412080050222386431d86530d861b1c66d839a82231c2c38286c30d8e119cc8e40ff8222007c38586ad0d661c1435881a10346067c0ce8407063638742ca81c501fd044601886c3047e0eac0b686ad0d66067c0d08320814f1b0c3638a3680634bf400f870b0d5a1acc36186b100620cc408882131c3e0c6c08b81af1746352470e4031857a01c40908439003e1c2c35880a7047e091401881a1035e069c2ca81132f9603fa089c1af087237a46ce8e3b1bea48243ae885102861b14363809c8063048400f86c50d8e00c404ec25d229900c6089801f0d5a1acc3868705023a101c39481ad2ec206a410280311b1a36fc6ed926d1bd900c60188d871b1238d46c74031803e00c40338755234602746e78dc105460754a39928b0452))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc6828479082a01cc77a40798c0e05aa039c0730e2601e48038d6880f700142d793f680f300142d793f700f630e40398c8b06fe19e457a8d7500f101ee0398713200e35a4af0969480f303ac5b54073810a5f240428af5051246a2035c3830f8e1f2487287e9291e4b1c1d24069800a082a033c0d3149101461ee8060809b21dc3f7886d0fba5ccc8fb8ea52de901260698bde8087034c6a24041870a0b143ef87e30faa22248f983130b6240846a2403381d62dea015c7e51072064c0e980590601008e154922280430b041c186d31f66177c55b4007818e0e8c31c8006803f02bc0ba40078fd61f54af14005814a001c00f824900fa0014010800700e201ac28c80a6800b001c385870d0d861b1c364802b000a079c01181c5146d008e003870b0e1a1b2436398d103cd001636180330056003c01080050d8a1b1c024805100ce008c6d9862324460d5a011c00700821c2c35687050d861b1c36494fd030621e40218023009a0bcc2fa8a3680cf001c385870d0e0a1b1c6dd8183008637ac0958dce80a3001c3638db70306010c6f2812b1b91012600380050e0a6152015c0490043007c003870b0e1a1c140308067028e00846dd844908aa36e40158db68043019c00f8069000a1c34010833f06620a2c12b8051006619f438586b30e0a1b0c36386c900e62d5c5e680cb058204442fa85b10b125d846a096e9184d01ce07f806080d30924003402180a2001c00f8067028e01a4020808d00e623a4010407391d202f2034c007003e019c0a380510e161c340cd406780ce014600f80070e161c340a48073033a470a019c051003e001c01981490e161c343828079010201ec841806100d236ea040c01f000e00cc0a486c30d8e634451b407b89b2586a03cc0070e161b1435686c70d921ac408b8e41243659acc1393412602464c0304051834600ce385870d0066014406a8079032a069402640798092014403080698aaa01aa028c01f000e1c2c386870500a2018403381470ac236ec36286c70cbe19743438d3680cf001c385870d0d8e1b2404d4051803e001c0288141028e5292028c033000e06bc00f80050e161c3438286c7009a01ec08b80431b75013600f8007000a1ab435981af242e01ea019c01f0066014403386c7000e1ab436186b100920134021853f04b5019e3638065846a0182028c033022200cc03e80070d8a1ab436386b108ce14ec02881170139014671d8e330a3e01aa026c70b0d8a1c3438286c70d9259ac7208dba80671c2c38285f4803f007c019800700e2001c00286ad0d861b1c36486b1146e146404088790182150423393f0809301c400340339c3e018401984491c3100ce03081130057001c36286c72bc9007e36286c30d8e01f426c84d700c2387c2058e170d0e0e5a003c07d000e00ac35686b1305e007c26a84d90d8e01e2015c00500663644003801f0d5a1acc36186c7244601340d78d871b2a00ac6c7832105fe19a409087270f86218c0d18d8a805700cc6cf8007000a1c1434c81af009a014436286ad0d661c3436181a30056362c1d990e91cba5d9c08b8049192d014600f800508c64fc2019c007003e10e4002804d00fa118c0d780331c46383c6e480ab025a01a43ae87490346218c6f24033809a007c00280511b8604b400381af1c1a00cc21c80670eaa46b48d180651bf24a6400a810880cb00140268dc30e0a1a6400381a3035200ac6ef8dd321d20bf418f40518066001c00f81af087202ac032875d0e921d548d680ab009a01f402880e3053204740968dc681c7038c157411d800a1c1434c804d000e0a6414a8dc71c1243a40d482fd2456375a071c0050e0a1a6413580070d661c34bb0843a80a31d2400380511bfa218c0d18ddc80a31acc35683210e9202ac019801f08720a5ca3782b3073e0144090812d24363712028c7490156001c02888632816068c6de405184d6007c26a8005049e625c6d1826f02b23822026c1ad000d007e00f80e300c20144225845d009a135c718401f80c20144230801f00f9038e00293f10d5a1b1c36194a10d62001c03080510896038c2a08461003d038e08886c70d860d2ca5085371b7204ec70c405180fa01446c380e3023a135c0888d850276364a08ec0511b0e018400386c50d8e102c6cb843d1b32498c1dd988a80a301840808051042a365a028c07d0d8a1ab436186c70d62102c26b94a1022215040e88d84809b018436286c708165082003c6c50d5a1b0c36386b100fa01440038061009a14eca10840b09ae5282026c00700c2014403e86c50d8e013426b840b04210136003806100a2084400380050d8a1c3436383c31c8e55bc0268021017b04446d940a5800a639203cc6c500f1001e003807d09aa1ac436286c70d5a14ec26c80798d8604ba003c43900a201f4002846300f2001c0528dc91c5a383c29180ab02ba069c05e8dd8814b0dec35686b10a7e001438286990cfa135426c86c50d861b1c0528e3b1b9e00c4113852307be348c19690e72cf5029635886ad0a7e1b1c26c86c50d860292003c6ad0d6201e429f807d08c6135426c80070d8a1b0c363811d024a371c71185230062029c11383df0662124c69141258d5a1ac403c853f000a1c1403e869908c6001c02881251b92383c055812d014e502c1988cc91bfd049603e805108c601e408e87050d5a) (q (ReplayFast.packedGroup 6 0x31fc8a7856d1409023e0029464810b0c445c7406780ce012c04280672a190236002957b1d65019e030806700964e34086993880cf012c03080670ada155452d914f1ab1019e033950d0096019c042d14f07dd019e002808501d6019c025806117225ddc047808d0ada00f2046c5db0ada2284046993d2d1247aa047c56d13550236160838310da21ac43b87c921ca1f443f781df29da0efcb5483a50cfe1a048f382ab04590216030804b0ada1554c3189dc80cf012c064806132724e9c1f7404b8046018402580eb00ce1584065406780ce15845a9406780ce0db400296fd0469019e0028067065a2ac42b08235179234ec56d8c250b520734042935725dd02162d487c90fba3a0cb7b90dd0e1209b4c2485f480e7130c1164067800a519411a404bb04e0182024c32d3209008e0308acf2702008a01fc00525a1008eaf39826802b001475b4007800e4cbc0398015007e280463d80230087155c030403f9312001a011c0072a9e001c14e80071312005463d8c870046154c5004015807e005400380eb01a62d9a020c1972ee20a3a01fc005000e00fc39a90f7002a025201fc0150cf203ac5364015802a008e9978006802b019c33c804b007e176c0118007002a0b041c18041139e5a6c2d680d51226010a00ac015011900fe0428015011a01242d680850046012c00382c1070600fc39b806b166a451c06a92e1008500fe01f80068093021400a8007012e034c024808f1a51025e00a802300822f72047c0070e6e16a4025802300d65912046c049000d021633c806780e6019a03dc2c107061f2a033c00722de019c03d8d4300461c4c025839f17ba3df416091430fa61f543e487eb228e04c41d2407b80ce01ec00a80850b5a0de49758006810b008c0208bc50a8e2f42040c56900c101ee0338023073e001c57780c300e6489cc3d916f150501ceaa7800680cf001c0338073264e2b8a039c02300ce005454183830582001c39b85a9166a012a033c005000e1cdc195404b800e026403989a7009619ec510404b80e6269c00385af00964cc4b52807f00ce07ec95e82a909ae4902033c067000d012e02580151492276430395a5008101ce00380730b5a410a039c0072f9e008c020801513b1012e00280070cf219dc4d381c3144101061c18041009628bc03987e911060e942ef948e80e70e0c3e487dd2a76451c03981f301b201ec1d182a904f2269c1bc828b2a5a099403f407b83721fac3f387d521ca5ce483b948e80e7451c06c953b007607cc44d83830db20b047d98547074a076c3f587d52e72000c27196630c361804524940f1495012e1c189cf22b61fac3ea81272e7101061c189710016291c2a6964501b61f1c3e4860521ca1fa4a76948f07460e9415284c3015e087a01fc0d31ac1008e04c8006802b45bc003c015000e021419682ef00460c645ef4023800e0054042832d202a19e418c8a82802b001c042832d05de005401196591acd008e00a8007010a01cc196901501d6012c32f80fb01460c3c5b44015800e0214039832d05fa405402582ef0cba00540598428802b0014003808500e60cb42d6807b28020db436990150a060bbc0758b6719122bc461a82c3061e0df43db917b03f221c49598123016e00fa003c07b00e61c4c00a8081011a09ac03c8c8917be0e0c04b80a523d601046b3865d00c203ac5b3808f000e008c6b04041810201ec00a808d04d61c4c03c809717be30d41628c8907065db4343929d0c1a095c876834d00825d5a04bc0050e260234135807901025ddc6b0808f8e2601cc046826b00f202042a88d45085215746949273229e542a046c005010201cc0479465012e35842a88d450192023204bc415011f0204389807915e102260f98efc8103001400a80730166185c12e946508510056039806d10ee1fbc43590e510e6212c43687dd022e0bf4366807b010202240478aa911822a5c9b491f7005a4fcc14d80af098602740c687b30f2200540ee815b2eb5023e039806d0102022438980790cf20292044c0050112020403987132eee01e404780970cf215746b040a786f61a7204bc00500e65ddcb184089800a020403981170d9a01ec2d6809701120db416992ef0cf22bbc554808306f62fb49599227229e030a044c097010201ec0448073012e03ec04081170d9a01ec05388c1152e2bcc9b4823b14da0c9cc7880c2814f19e404bc71304b201cc0368097014b21b43e4807b191203ac61a8b6701374774161804c812f0204389825915e2025caca84ef0c2a184c892867b1a05025e002871304b216b41b692ef1ac201cc2a88d44810300140398379082a02042d680c9012e351497785511ac1025e040833b280e001404085ad06f24bbc04b8081019201cc04d86771a01026e036886b21ca19dc60a8f9b19e9025e03d80968103001404094650136578403981390aba308204dc081082a026ca0396668137501c61a4081882a026c0758080813b0dfcb7a83510d4e0b24163815b0f2e469c41c8177013e1a0c02d864681370de4039806d10da1f248f280d52e3e01ec039809b012e322204dc06d10da1f743e481170d9a0dfc067870728fd020620a8073022e01ec5b38b2919c25a1203ec607180e11ca03dc07300fa020403d87891ac20b5c046c55d1a5101ee03e807b08510206af3807280fb1054bc580b480e7) (ReplayFast.packedGroup 6 0x7600e813f18850076389801d00ea3b040124075803a16a4b598e64803b00740078d710abe34e403a8e6500ba020203ac01d001e35c42af90151a71007600e832d202a399200ec01d0b4e043403a831c803b35c400e914f00ba355c04fc54f00c100769518ca2802b007427b80eb16f2005404f8e651f562fbc0a39853188614d40aa815c813f007400a8c9706f204443978d7f011e054200ec01d1afe1cbc0888379028900766ab812d013e0074621409f8dae005464b80eb16f20d241bf82c3013e1c6c44188890fba1fbc1a783a50366052204fc0eb16f20b0c00a8c9706fe168c2bc85b1013e1f243ee82e505c65bd41a780b90076075c0aa815b0b2e1e4c3d181ff04d611fc732409f8b82005464b837f0bb61b5c0758b7913161fa444183a507461c64057829b045a027c8d381611cb2036c0878d3882c303ac5bc82c3002a325c1bf86d70af2056c9e284e9170e0b9412b87c70d421d2a096cd57002a325c0758b791ae205bc0b991df0b6e2fa444182c130f61f243ee81b3228e03549f28c4302920d3a087c5db025900762ce810f0039054e3c48c96804b35fc2ed802500ea023c1a48329023905460be8d71019234e40a88153036e296473784770ab63d34030415382a2344c0648d3901a2310c6b897330fd21fb4415883d1cde001cafa84e10afe12242f2415181920344621817d02de35c46ba8b79064e054452c40d182fa501c7328d7102a605bc5f7800701a20e943f487e71056439438e871b0cfa1a8ca8c98ab0afd03462d7817d05a60db4379816f1ae20e7c0d981b714b20c9c06895cf02c204940ca82d91df105f66b88be90306310c0a9817d30f606dc52c418381d605bc6b88b79030616d4bdf93eb2c76220c44481f304f21f744eb8b0283072de428c816f073e001c7d185a309ee16c42ca815502c204dc8e782831cc905f65f4914f1a72048428c816f1ae20d240a9915d30f6220c44281b30f9220ac3ea80eb16f25ce48a391a101aa457c9f2800682e705bc6b88d5723be22243f7817322b629620b9cd7102de355c8ef88890fde220c3ee87c9064e2de41d183a5036605cc62191c524b647740a4826d000e2c0c1bc81779aae592c0aa95eb0b5a45420b9c16f1aae0e54169941b2fea3bbc003416f873e1c4c29a838317d20b4c0b5c37b010505865bc815502ba0584621415d992e04dc6ba91cf04f22c0a096cd710b5a00942789317307253c406a8b79025a1f1c8f28c4306da05a49bb82d9213104b6c1c8b79239a04b46ab96a129661714621815511fe471464b412da1ca4c5c99486d7025a0db41b9817d0a6a3e2a0acc5db06ad054e2ed85b10b6e57d496f8d5682a3157c69c414f86e600fa09bc1372389052662187c923ca47742d180d502aa183c58187dd058609d4b7a81479afe05161d68e64828303ac5bc413f8e4a2c0c13595f11cc904ee33b8a3e81e719dc5ae40398072050439a80f318fe19e407d8aa681e7034c01cc0f3007204ecb9a8c7e8277050409d886d0fba1f240758b270cf205145534039828204ec43687dd0f9203cc0758b27190604fc4ff8095007231fc33c8aa7002609f201cc32d01e20e042d792b90072073a0a0cc5f0cee19ec0a08c7e827703cc641806d012903ce641813f13fe04ec02e80f318fe19e46588aa68277320c0798c7f027603ac593832d190a19e48f58aa710da1f243ee867718be051600995e117f1004e8ee91e503e6004a079cc83027e27fc0a28c8501e60cb20a2c713082a2a9c33d900718bd04fe09086f7027e5b0a0a1c6f705de09620a0c415154d04fe2b58c7d011e2a9c2b680610ad631f49d7973a8277045c32c848d2dda0b8209ad69d05c1001600290f482670014735412f800a4a0a096c0052e0d04960029736823b001419b4113800a3e1a088c0052555043e002971a821700147704109800a4bba07fc00531f903ee00290f681c700140c440d9800a5dda061c0052df90306002956c817b00149e040b7800a4b2a055c00524ed029600287108147396409c405da0960172043c6df1fc101761fb805d22161d8202ec8cd24e64a8c2ec83f72b52021c02e92dd014659a41ce80a48147028c6a440a582da3a1484f40a3891a013a043c0a307ee16ac1b68381010e3a247e340878b560db404381610331028e1dc80f906da099c0b782d8813b0354153405d89aa16ac1fb9273094e11f495f84372b220fdc9fa95a925ba01748b7927306aa5a2a02ec5ab00ba1d8426991910772507c0c1822f0be602740d681af315d017693983f7021e45bc26a810b00de0fac96792bf073610dc18c846d0bb2352402e86bb0f7a03a4a2a405d81465154074847b045e41c433581f104920172051c6b721c208bc5649071049219ac0f8409d84e60fdc939843708d501f61fa85ad30be03a4549816700f902662d08006812b008c20a802305025a3a011c0eb0046012c0308095012f0014a32825c812b02cc2b08ac48047012c12e802301e2019a011c0050046012c12e80610cbe025c04a94650cee02cc5dd93b5070647ac43587d110da1f2433c9739228e268409191ec812f0014025825d0e624e3419580b30cf219dc42b8559158d0256002804b01660974a328a8c80cf16a493c81cd2b5264dc9d39203032a06a42f94023800a008c025825d28ca02cc07e404b8046019c02580610aaa))) (q (ReplayFast.packedGroup 6 0x4fa053c0190aca15745678a4e8137026c01180d5003200142ae966b014e559c57c8071038257ec0a581eb02025ce4c1287d50fd6033e13c96a88137006437b8031acd6328c66a8030812f0064b3b407980325952019c86d0f92026a016c2672f51001603c85a90e760014196801900f201140198c9b0b5203ac538814f01b22cb458e802d012a1594086402d8e7601140758019005a135c5a4407981d6033c56795c880231b3437b97352572560420a858700f2004404b40cf81d607842b5803d0aa2157419680eb00321bdc64d8b4f082a5cd466a804c8167022c0bd80fa814f0cb400c8232812f5cbc029837b04d216ec38c40839f52001a026c6070dee0a2404a83430281006633b804d003202cc041837901920b5c62f895d0aa2318a026c04d0166006404180c9014e33fc04785511a1d013604b80b30032020c06491eb10d621dc87287ef019e4fcc2d8804d023a03ac0f08f9b16850476b9981b3161d01368f582c3009a4dea067c083011e033c09c80b30032020c0648551182503f60578150819f025c05980190106032406790d706f62fb4c94848b000e5314b2440cf81060dac4ae825c812f006430b81170046593c12e40198106025c0758019011e020a00cc0b3019e07cc036886d0cee0cb43e4808300322d348ee940718390066067801900da21b40f987c901fa15740dd40fd81060de40368677016609ac1a482d301fa0784bf2849481fb045c036886d145a141c32a40198dee033c0f980830166006433b806d10da1f2408b832d168233cc8ee8c1121ae0deca6287bf000d033e08e8061046a03f4036886d023a01842b080cb065a03ac04180b306f21f743e481170b52036433b8b4119e6033c608411d81060474ab880b30cee276a07ec11f010502ce04180b300da21b407e814703e6103432a40ed88661f34c4540ab8b5e0de4148971f0156098c07080ed3261051eb608082823b0ae412a402d80da21dc3f791f72aee00b208ac20705e25c74beb956281fb020c04583790b5e02cc10080eb011e0cec07e8e3f2b9103f615c931d2d6e03ec774932281a301b443590e5022e58fc8be94c50cfa0342041d5e70105030e2c98006812760240034083814e024c33c808306ea024c07e814700da030c0a493f8814f0c640a340938cf2051c0418093014e0c6454f40a78c2e051c0538679012604542d78083063204740a9800708fe622c58480eb0bfe1b3c27f867900da21ac37b8a752fc213740978b892a0e0fecb8c415382a615ac4d84153864e29d416192bf1612433c26e84e109ca04bc57093b715d90476379855115d9045618c81148127020c0538679028e01b443b87ef023a135402e815301262aac016953f23ed024e04186170cf264842ae83270125054e33c81390aba2a5208ec0a70106018408e85670271047607580a717b601840538679028e01b406187c90586477402685671555029e0a3806d10d6439439d80a709ae047436681c5203216c4aa08716823b051c3258679023a4bec03098f101861f2453a91e501aa054c970855515d9054e030856115c104760a3808325f619e40308253152a019c2b6899a814f051c03680c301060474053867901fa0dd40a4c7c90c2e0b0c8ee804d1609047699486ed0239051e30b802325f60972061c0830c2e21b4441806d0046097498984d92dda16a439d80b30186575cb2785f12a4e16c4c818a8f0e35030e1969329020a397c9e38948814f19dc33c80a731e229a2053c679010602cc036886b21ca045c2d4873b09ae030c1bb8a6314ca29d49b492c927e5020e06c825d00da21dc3f781170c2e19e40538147000e052455588c5135213ec08a808306f60e941d1887f21ce06d42df8151853605d2041c2d3010505260a3800701b2097416981170cf2029c2b584fb136205aca62414781b2029c30b8bef1dee15ac42b40a78292051c1b680c3065a0db430b86f704ba19e400c811700da0b4c5708ac517de001c43294c5014e2b520a4c0f1229e019c12e833909f61764b0c406781e2185c3b18066828f0db40a385a90b5e168c0a48006828f051c1b68108828f0db40a38149000e05a418683d505b200a40e08f3482930974169806d0a060cb454697e51ded051e12e856100c2135403783eb072a0a7a0a2c2fd130231aa0a0d2b9025a0c2a09fc2fd091a0cb437b830f229a432c402863929da63ea096c01100f1044637b8334821f1b4c89b822100b21bdc160953b228e07cc01d80d507c6043c1968111002e157428296632f5a4c7c6b94017873e0bf469d801705524e6a088c007109213ac27084ed0efe0722087d69309ba2122086d31331e200f2068d5ad000d024e065832d14d622e45708093245101d62b08060804b15240304015804a00540a94025804a003c6b88015192e4e040ac4025802a2b3c64b401d89ca46c499c888302aa20aca66967c802b0504012801d1afe005406c80d0802b00941b6801d002a001c6bf8d571d761b5c03a871b11121fbc1d281b3018635c40bb915b001d01d600e816f1afd009600e8015073e35fc6218535058600946ab8ebb0dae40b438d82a911061f243ee91dd2dea07cc12b826d2a3a2c0a012c01d002a00946b88c4305860e7c29a80071afe05f40a88b03257e0e6c9fe88830f921f748ee82752de900962d4802506f20422012d4831cc9) (q (ReplayFast.packedGroup 6 0x66c0e094fa833b00dc3039007022e19eca558018804f00841b980190cf219ec0028027022d066e2c0883310621f8c443928e833316c42da85b7000e3ea40a140bb87061fa405d83a4832f1cec26b98b482b304fc2d881590b6e3ea401c41958a4a3ef20c9c677021d062e33b8679023900de10e80368277107c03041058276287a01bd0d3006e5e1408283ad02d50416948810521f6397c96a832c82e319dc088404d85860b0402640a38146078207bc6df01ed04f608b81fb0239007609e90152bc2099409e80d906d6547c9b5820d000a032407187bf0cee04448528007021a01e433e801c827b1c94af0826501b20dec0b8976d02ee0dac00285ff0cee043403c812f0daa1efc00380ef057e0e82071c2db2aad008612f82d700425f5201fc67700f10086075803f2a520aec39e802104be0b5cc1f838f035e06ac86d97e9271e093c233853d146d0086010800f05761cf401f836f050a07cc132825705ae60fc115837b01aa04f42af80cf170e012a01fc371007e0aec39e828f0516062c071818f307e06ac19f82491c9a003a0b3c167000d004e3e487dd002502260ae8079022e043408780650222047c2db963b06ca0224083418d8cf200120c4c6770009005636a93fd2aa6220a002c0050029060e00286aa801f001400740dd800a037207ac00501e902b600280ac82fb0014348417b800a19420bbc005073505ce00282ce82df00145cb416b800a39920b0c0051f4905760028e9082b70014b924159800a5b9a0a9c0052b3d0546002856e829f00142b94149800a2f620a3c0051861050e0028b6082830014600413f800a3242097c00519e1047e0028bbe823b00145684117800a2d2a088c00519f9043e0028c68821b00146864109800a252a07ec005165d03460028b1e819f00145ab40a7800a2f32052c00515bd026e0028afc812f00145574095800a2c2a03ec005193d01e60028d1880eb00146254073800a357a038c0051af101b60028bf080d300146a04065800a306a027c005153901360028b92809700146134033800a2e02018c0051515008e0028aea8033001453940178cb60182008d463000d00160118095000a1bcc00b8010800b001400bd483002d0016002803109de0046011801100320fba018c0050046025400b812f077100b62788006802f008c04a8319000a008c04a806d005a005c06480330061005e00285ad002e042400b8033000a008c0309937003264e2019c0050dee096200bc02d000a008c04a806d0dee005c1bc82590061005e0028023012a00b4036886b21ca045c03085ad002e006437b8011014a4afc01896b7077a080496a92212e96282c33e868f0dfe5b74027912d21a234542648d728063006400b803100f22c140199676805b0014011809500da0db41699407009600b426e84f509e613bc026806523a64ae2032c0070032013c9748b04805b00140118095003200b48a795950c0e184ca0a950c805b00140118019009a4b541f7800500460254a03836d01d64ae4016807c809b0d74002404b89160012011c0232ae200640028023295e071c02e8cb12d15012610095168047001402e80110032008c684856b0aa2215c8a7833c806300641914023ac9e001200bd381000900460a18005800a10540084005800a0064008808f2cd500160088415002e001400c85610aba152c0308cd526263532002c011004655c4567802300e2005c0908011003200140f9914d0572432c99f951c800b001419680190aba559c0f58d7312fa01ec75895732c7602bc14d8072802f004420a801700220cb400c8d3b12b2012c0188c730092045c366801104d658fc5f692b30e9e130c07e404986f6435c0d84031802e00446608064802f004400b8021867e264200bc0112ae2004420a801918e6002c01080170015008600c8011082a3354b4340178032004420a8bc9000a0cb400c8011082a34ec010822107061b3421c86f72dd607cc01898e30842005a018c005065a006400884151a760084b7581d503e608841c186cd04d61bdc2ef81b910fe4fac91f8016802300c4026804900225ebc2c381108023013403a832d00222b8401886f70cf6401c679401180620cb4008806c809b00c419686f7016a0132008c86b21ca0042024c04500630cb400c80311a760124639806900462f2404b85a919f2042204bc03100320124639832d1a7601a45e483830046001400580210aa2347c8658d37044615ac73780072f7e531444286390c6a043a034c03100320124639832d1a760014036806900162b1401980d104f60dec169856b14660cc497a914c80d301b40188019009231cc1968d3b000a00cc06c827a809301246288023006259a45624049803200c437b8ac52cd2328a018c097006200640538049013615944ee8a0500d2215a024c0970032008c01893130091029e3c48030812f00c46288031014e033c62d8096819f029c01880cf0032043454d867b18b63062086c0a7000a00c4196810d18b62c12086c06d10da1f248ee88770fde045c1f440a780320cb40678005014e036c03688770fde21b43e489ab14b627ccc9691dd04f247da067c0d90061029e2b2806d10da1f2401880eb013603641e7409b8ac20184989803180321bdc018809b065a00640028023014e157457c8d7317c232348a386050f8e1f2487287e9019e) (ReplayFast.packedGroup 6 0x48b207cc0cf000a19e419398f11ca103a61bc84d51cee0ae4c9382012e261a6c08986672e090396b6d82712579036610780048193035c10140c5ad22003a060c2c10db23eca046c0c901b20314aa780c102a613bc76b808d0b5609cca7895c129dd0306aa780d90182453c0088037270205b40ae839d2141023606c954f01190366062954f05a1031696e954f00ba071c0b540c3992645745ce40c1a2de030420480c105a2030498180c3313a039421392b4818713bc060930307fa03ac37993d1023603149d29767323103060618707246a030c2d580c0818745a4489801101d203e406082d5179e4e1a060c2d502d502c601b80b10cee001430385af0052066431586291db252acb9740b18b5e16a401485ad03321c1c032812f021e043403c837f01d6006416180b1000a05ac15c938502ee02ee36a85ff01dd02c601485af00ca0dfc0cc85ad025e13842d4810d0e0e00540588176813b19dc33d8005082a026a014c01d006e04b4008c18d0021009e08b813d05c5004606c801101820272008c01d06da00dc04a8011025a001406184c502320bf41698029013a56745d38b5506f63e9c01383632bf20554b258160813b00dc05d40298052027208cc0c3003a026c01b8095002216d404b80310bc661ea061c01d006e030c096809b012a00442da8707012e0db40b581e30062523c443883d0bca06cc0db800f2b9e0ed43de83250d1e00a45aa864e818700dc05e80bb803a04b40b5409d803a062a014c0c1003a00dc09680050052007401b812d000a01ac008809d0176025c04a85b5018600c436c8383058258ec30d80ee818700742af800f036a33540c140bb803a00dc096818c813b007433c80a4805319e404d401182d2066404e836d05b202ec79a90ff005206bc00840bb83320db40d181a12ffa001a04ec19b033e06a200ec725011e02740b4836d003902761b6809d003b099400e8360813b055404e95e1017604342da801d1d4e563c80090d702ee11d433e800929ca160a05dd48703110276a4380052bc200fa035c0eb0031012603591fb00910236064816a810b050c061406b80d61014bd196b702d501ae0248085046201ac35a864927320f14337406b80925e8c035808d013a103c24c988a813b1a1c216408d80920214118986727321a1c1e4864c810b01ac02480850d6e1aec277967e810b5e8c2d6806b009202141e19867223e4144064914f0ee6023412786932bba50c4a3686111fb204640af8e9e810b514c024406b87fa01740b583ff08d2012415c806b049e08c4a8b406b87fe6452024c037008e02140248153000a017401f4049806e100c20a80790cf60252023c08500d6011c024805d07fa06240864049808e021403581530806043420a867b0135011e042809d010a0ff40a5805d008e021402482d7021d012604283fd0311011e042804701760ffc1fe8005029619dc02e8049023d052e02e816a8177021404ec2d102a5011e02380eb0139011e1c18713010a05dc0359103098a13bc016850b198a16d415b93fd008e06cc0db8885001e1f540a5810103560c0431d90ba813b02149619693001e03544e78018810b02140e8873503ad02160e889890e6a520437d808500d61354069873501d64cbc0ea809d03c2154c5ae409d806e027401c8d4d1ab246144e7409d806e077416081db191a25f405d87c906220274b4941d5a292215a0e8c7350df6034c01b808505fa01ac075932f0ee607440ea81d903be28fc52d991b007a281452782c10b6e2adcb1d93eb04424f8a0efc1df16da07820efc6dd006e0b0402180391a9a35641c181b71f6618e48e541dd993235cc9ec83111889076e08182c1006e0bf4bff8311156107661708d7d1ade2ddc52b8c950b6e0b0408198c083ab005c170803703aa327452f8d7727b20c4462441d5813e323c0f08a51020660948a48afa810b45bc4c4808483a30d04c73408580d6074499781d50e6a1bec069803703b22e7c5f58bd513ba06dc3e2808483b3074439a801703af13548a48acc83ab034c5f0801709aa1e2a0e8c06b22de2f8c39a86fb05c24cbc2a989de837f03540d8c02d02861442035c4d90362407488181b10e065c0c8419327264a1b9cc228e6301aa1cdc869898901d616942ed804503a200f40e981d5002e00bc17081bf14be01aca9941d5807a0b0452d8a3f140a451c3e480ba83a7277400b89de83a301140e8804305c2005c5ea41d1808600e4170801716ba4d546ac41bf8086281a0d8c04502a5011e3b9804708d206c480e81532b0206fa0d8c4690362054cacb84da83634cbc3b9415382ee005c002407182a601c42d98072813302640d281b080c710e40314151887205420a7c439029d018620c8060839f106c03041cd8896018202fc05f00c1072622b8060838b158c03041c3887a01820e0c41d00c106d62ad8060800f165400341b18b2e001a0d4c599000d069623f800682c7058c003419f8902001a0cec5d3000d05a60b48006833713f400341998b46001a0a1c59f000d03f627b800681c716bc1a940ab81564c72068c5ad0599033e01b900681671cec8f04033865a34ea013c36d01c5000e02b80028033009c07e80370066067400286790cee006408b808f2bc20de404585af0166078406880070332066c06782cd0192003c1e68142833716bc04584e127be)))) (q (q (ReplayFast.packedGroup 6 0x19dc03c837f00c9005600c8021002a00dc00e801100260014003808d0cee044403c8065021a592c3e283cd02aa06cc062401580320044003802d0042023496a9221249a050c01b96b72e961bfc00a40218e760044003914902d50066008816a8027001400c8193002301ac0098037000e0084003805d011a00440118bcf01da004c0138037198a01c485192c30d6e0be40a990cc8047004c003805d011a0de404580d12145004e01b8005011e004c33c80948027001c0098029011a023c0c6802300820aa436b837f00ba009c0028197016605dc0a9867d0bfe562c38c4029800a023c0088679009d004e00380131d8200640148004802700640028013005319e404b4013803200440a0803700260cec0034027806e0064003801100d6009c014804b008a017400982f5006e004403580270052012c0228013000e017404680e3257e05ca009c01311060064003808d02ba01bc6ba807d23be04fa022c0050cee011402580270032004403582df006e001c0468088808b009c003804d008a00640028677021e525c029800e808b01140024053809600a401b80050cee01e41e6810c809b4afc0038005011a05dc0e08170807f00fc002404b804e3b040034045800e02340b84029800a004402292bf000e02340a38177038201740144045806e004400c8007004e0de4002815d073a011407886772e3e0192022c0070b5a0064046816d01ba0282013c0050cf2009a018c6d70e3616c42de8092804f0064008806b006e0014003808d015a025c0278023012a009c04d8067001e052c02086d700b6073c03080310e361c642d885bd0536024c0aa94b126b239640fb81fd015e0322020d02d026e16c42de8155012500c644188890f921f743f791dd23ca496cb9981f70076035c14a82e6804f0b0c16f805b000e140c3e283651f36041c1e680af11061f243ee867723ba4794bf78027007602e402e80df039e1df4a4e40298cee0192010c5ab011a00b40d286ff034a005200cd381000d005601680848013137c36b874a800f03ac004800702d6005433d8037003202543038029016a301c315804f012e5db4c0781f305f605da00ac009000e05ac303803700f204740758019005202d4315817d021e07cc07240078012007402080210012001c018810e800f005400480452572001433b808f000e089a022c045002a0024047804b009a089a025c04b009b19dc06c404b81fa023c0f9826b006e042403c811f021a0dfc02581770daa013400c82c30f965b6c95e94db03720a5433f8174809b1bcc07e82cb042e049407381672679012e306976d212e095cb6d8018808b03ac022400781fa06740cc8006808b0bf400480370042007400a8019082a001433b80790332023c044851901fa3e8c2d8800782c6001a00ac0210012007400a80418062019200ac009006e005403c80318cee10540024015801200c42708015006e007417e839d0db20e14162804123e61c642de867d008a095cc4887df0faa212418185fd044218f4337817728b60ab4a898171000901161c286d90e3219f48f985bd0b620b1433886730d42603c35d86b528b615ec00287d30cee0c14823811080831b641c282c5110622143ee8fad0faa62442fe830304ae5db433a817728b618d431f90bc8063002400e812f02b619dc02080050032011415692b9001605dc0f9973127f900560048015006219dc0028045013900c6047810c802b005400c8031008319dc10c80048063047c193855f001d00561618015000a19dc087837f0a8e044405d8177219606d200ac55f001e0de400a837b00a602c416893372572498407082852fb1005627082ad002a05da004c0eb0032013402580210062002407180ca801300c40758019009a012c01080410012038c09f4009801206d2026c04b004200c401b806900da03ac026807c80d3010401b80092bd201cc03492bf02ed01ce018800900960084020834902b60dfc0da813e80d31b54075801900960084020803100d21c6c009888280d3038c0ac404b80820024067906d0009010600480cf000a19e402080a5038a316c007404186f2042a018c03102160de406780050cf20102018c0cf000a19e401880418052013a018c009003a012c0da8138801300dc00480cf000a00c4020867926265af2020c031019e001433c80a50012008c2a3809a8063002400e8031011e05ba018c04106f200c401084d50b5e03ec04583eb040e0454bec816c806301040108009003201a4018806f8072311c0a440698196311c053404180420024ab8804100e600e4071823d00310106ab88021003a00c400580690196056c3e28f9b06ca06cc44182a906f21f742d7808b008100c61bc854d001e13542d7808b07d602ac71f9322801301bc01b803100420074004807d00ea01b4075804d988e0062004c0cf000a00c40378037004200740ae90cb02ee00242ff84d501d60ae400c869b009a19f49a6888310c2020c27080130095020e0ce8082806300dc03780cf000a432c0bb80090bfe146433c8029014a013c04a817b00620b1407596690032025c07a809b01de5e84041406facd21bcc06780051cee19e401b84d5219605dc2ff80e9005202940278097015a025436a80f900320b0c2d7806f2e2603d404d80ef01fa06940d48167024903d601b80950052013c98988e901ea) (q (ReplayFast.packedGroup 6 0x21843a8851d060d003600180010bfe0b0433e800d009a0dec1c280d70cee00648008078809f00e427284df016a06c4027810f0a3614747e1404d8daa0c0c3e987d710c2212c26e8647082e013428d8038810f043c0d8404d81a616c455b4047816a137c041400d8002000c2ff82c10daa18c433e800d016a16b406686b70a1e011c96b804c801b008c01c84df10c21f4c04380e7008a01f2001c679000318c433e80010006001c0328699008a03ec05b80a5001a18e432080ab01ca017c03b90cd0e2a0ad40d581a12e220c2202fc4971d9210c2006c007000619f402280a500ca1a6405b80fb010219fc34086d5001a40dc74d805f0e2a41cc0d181ad202205947d0405f829a41bc06a81ab0342195a006c007000619f40008045014a019434c80b701f6003433f86810c6602440fc81f50156017c01c80b3811a0374030405f85821b543188519010e10d43e9807710c2017c27384e9040502ae06b867b0155024616082e30f8e1f440438083804600e2001c00105821b54048863d0446020cb9c80b3226e2124a9d914703f204749f581230a4e02fcba480030f0a138c8ca80de8247049c8a3411d8002024405991372b5502ce36a86810cfe000431e80832e720e0c16087eb110a0e941d1948f055609e417187c70e96149c05f812b0395020e1c1808281230e0c160913101071f4c3ea87c90fd65552000c67d0002001c0738082801b001c059400185821a0436a8383023a015c000800d01226164c1287d503fe1fac3d1988f0745047633e8123023a03141c182c10cfe1a0436a811f22625ce431e8101003e16c406087e910c2137429f4123858219fc340867d0245007ec3d801f27d5048e0038383008a039c4d588c9023e450a08ec00701ce2b9a06dc2c100720e0c33f86810daa19f433c80db0c720c0c08f80e71179036e01c86d5070619e42ff82c10cfa048c1d187e90f92218417284dd023a035406d80e72d262b52091c67f00720e0c33c868100b6016408f9739003e0b041d287e90f920b9433e81270239047e3ea87eb01830e9400f83a280b717fc16083830daa030418187d70faa212c3f586470746016c00f411d800e019401c804501d6039c01e8a3f134a07ec34c82a92ae5032631884d9086a008406686b50cfa19c486d82b50b52032208dc1170b5a144435b80cc822f16b40c2804c80a7420c029410fb08a014a07fc24300a503ee1258052816f08fc0294081848a014a035c24900a5009e02980270cee19e405b8a7d00d6520c542406b80a6009c33c80b700d6266433b8a7d01f619f406b808081f7014c33c802700d602dc4cc808b036e01b454486d50cee29f4032969f017a29da05bc05300ca009c30b80b701f603b205bc053001e0ae403280270cee046c1b580b728be44bc8648117041a063c25286bf0d721af4ae080ff06b20f2c91781330a8a45240878bb88237014c03680e70cfa01ac0138119177a2e144e986d52d3e06dc0478bb88233019407d411780ca0dac13280b7225e06041b04115844a0a6c5cd41138bfe04440fb81fd015e044c0fd82c10db2007c02c805b30b21f5c42586210c8d044e16086d9098616e4a768883110a1f2443087d5228e5ce409182090f3a06f2088c5ff07060b0436c963b291e2adc9b9936730f607dc0fd81fd1106089405787c9228e479c104988e81e30664078410f80ca043c33c8677150221f45db410f8a8e01a2086c065134a21f450f410b8aa62d0a07ac01d0272078440f800a805f00bc07a8bc0819303240d781a10be904262d6808d086e48c4279850e803300643d740c38032030a017c019028900160178004820f0064c8d40fd80320f6a07cc01905ed03d600c898081e3410c00240efae060012076c01927ad03a637d800481cf3e2400240e584fe0012071c0191561038600c82a081bb4c9c00240d9a902001206bd0910009034ea6a800481a35d3c00240cfa43e0012066d1670009032e89d800481931cdc00240c58dca001205dc6e3000902e600c8c8e8073006401c40b58032032a059c019124502c600c8b22815b006463340ab80323192053c0190739029600c8a0481430064501409d80322cb204dc019140d025e00c8c94812b00645d0408b803229e2044c0191619021600c8b9e81070064556407d8032267203cc019154501d600c8c9c80e700645ff4071800a1bec822406f800a4c9c09a406da3f60012035c345000901a6002873501a62f2433c867714fe03ec5da4067a6da05a2031c0631f8a053a032c735000901860e280810015014e4408004809f00140a1802d0a1e0fb442d404da5d60012020c00501a635cc020801723f635da020c041009700140698d730e6a19e48a48afe808b4cbc0024041800a01040698d730016014439a867915fe0cbc05b804514aa0d1425090a6808b07140054041803200140698d7300160144075916f07b60e7485090b9068a3e1452a801d1ef500fe2d6808d2d625cb2014c29d0009009e19980048047553c0024021a2de001200ec18703c100664c48004802b00540e181c91d89005676181cd216d004e2d69843019a1442008c5530a9a002a007c32f0009001e0698005800a5e8c00340058026006400a8011000a001c046867702d6044400e80651d82525c08683cd001d00660088037007d00560098011006e001400c801d002a) (ReplayFast.packedGroup 6 0x340398037008a008403a809b012a59143e387d1207203a401c4005800a01b4001867701590016001806d012d000e006800f002600240018025000200dc022801f0cf228e4570808f0aa6002a001c001002600240078037008a003400880b50cf2005c51c80051346000cad880f1001616d40884017800202d401b801901663492008c009038a004c0048679008a00140008023200500260008013001e00dc032800d01d2002401c8017003234942af8d532ae24122004c0130bfe003400782c1008a00442a684df0a8e00a4004801b0f8e0284a9e957100f900a603280e9006e01140148a548023000403280e90026003c01b8045001a007c51c80290021007e00080b50bfe000c00c8eb1003607ec27280f11345006e00196632d45005e03280e9006e0114522803900063ac40fd86770219004e0078065000e0084022800d002e03a400082c1006e004c5198a5b014a041c51f85472982293c3f394ca802700040098019006615346ac40178002001c00b81c500c2010c06e8d1e802f0004006800f058200dc0038021008a28cc52d80a5020e000c75895b129da2e6c0f982a91106222411087c90fde093c8a383a5279e03540d9819102aa00d403f801706da4a6c527400f801e00040108007179201144ee806501d215345ea400f800200840348045003e09ac00782b9003613640e280048037000406680c5006e011480180d10035007e06680c50cf2008402289990a9a2a0200dc6770042009c5e0401980065b52006c00d00460062006c01b008a00f406e800c8037008c97d80198002011401e81e10032157c5a74019808a00f42a981e0802f055403340158706451c3e387c921ca1f443f494ed291e0e8c1d2800309860a6c057802b0d05004e00080b50a9a00e2006c001038a010c5a74001800201941884001806e008408d8015002e004c000855300020054006808d014e176c66281b1021e004c017804501aa16b401694f100ca033c075842f019601c412b86b90d6a01ac07f81f12a2d004e00a808d0002176c0068cc50362043c03280cf0212017496e80a7007203e41708013008a0412009ce61036e03fc81590230c764032006c0150002029c046800d0242004c00d95c30032398200dc015002f017400b400d8002029c00695c30b5a019406581e90d6e012428740198b5a0194234801a802b019404680cb0176005409d80fb0d3d005603280cb0b5a1adc28780010bb6029c0468031009207a404f80f88003000407e811b003e005404680ef00a6043c03280cb0d6e252402484411722038200ac00101fa046c00f8065011a032c07786b7021e252402484690882003602280e08003046c003806d0076023400c800d014e0b8421a800101de005402980491d8e073485e400181d600e409c8bd31aa60784b218d4d2ca60004063969f29b60454089403b811a003400f80071a9a19e40078ae48033023400692dd00ba006408d801f106d006e06c850e8033003405385ad00ca023428180cb0d6e1444287810f022e0124234801b1f7a3b1c81581510152208c03191ad2fcd00360538065011a003400c85ad005e043c020402f8b5a019406586b70a1e118c024802e80330034053801880630ac437f401980ca02342d680cb0d6e02ec2878511007e012400c402f832a42f200cd0bd021e065200ac0530029003608d801f06d2007c09c80a70a060b7cb6c8019005e00340238157009616f40189029217e220c3e481bb054e00ec09897791f29011e7fe97ef0b7a148429187df22722f9a006c5ad003e01940aa800d01aa010606c8510805f007c04981b102aa0354006401f80ca5f4200cc5b105be02346628019003e030a00cc08d198a04e4b6c85b105be029c00c86d70e36007e44187c9037e0a9a00cc08d00ca01045f392dd019e01146b981091aee004c52a85ff020603dc28d8fba802f4b74017867701c50036ae180a28007000c000867d004e008407380d7000e2a1a001c0eb004200040038003004e2c4a001c001004219f40038065008a000c33f86810c62039434c805f055203ec05b807720e21c5415a83a3035606843f487c9001a18e431b81d31f3e04a4807400d80aa40bc054817902fe463c3aa949f05d20594a138fa08007000433e8003004203ac006808900ca001c0738699010a022c04080b7002e07ec81b864120ad000e001800d800219f4010800701ae03b2001c6310cfa017a000c0eb0006000433e800d01ae001c04e8677016100360018001000e027403286310cfa005c02280e5007a1a6402f80fb016e41c438a82b5034206ac2204003804600040758003070618c433e806501ca1a5c34c8435016e0ad483881a70192078426d85b50131000e00080eb0cfa011401e8023000e035ca7381e10aa603cc0854001800600343208639000217fc16082fd0daa18c400c871505fe007c43088210a5a020a00fc065008e023401c804f09ca10d40438fc28033000c00c888305821f4c01183130071006600080030daa0b042ff88610f92451c06a8047011a00e427281b08007003402c8003000217fc160867f0d021b541c1811f2e72040400f80c10b621fa443084dd0a4e036c062853e801b000c00082c10cfe1a04006913128b2016a006c00d003202d401280828033000400680170bfe0b0436a808d007207043238847109a))) (q (ReplayFast.packedGroup 3 0x19e403680170232003a008c007017235bc00680190021004e0228a5080230054013400581d6000a000c0eb000e01b40018001000a01140094005800200dc001800900160014006802100225b5433e80e70cf2003a000c037008a000c00081c514ad000600d8027003600340028003000258ecab98eb100f66094261829b015e015c738817880030034022800303f600740f9936b00a2011400180f1011e06d40008a50803b07144d6401b808a000c0e28a5e8003000407a40198002007200bc00119dd004e0008a34802300045e5400f80022b72005c0011a6d00260008d3e800b019400280bd00da000403280b50006) (q (ReplayFast.packedGroup 1 0x4a003c003000200246bb806f0a9a4c4c52f40038006151c0368023000a0b82001c00301d60032001c00705be000c007806d0015003e16f80030cee) (ReplayFast.packedGroup 0 0xda0014075800125f6000c01b80070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38763 : (runProg 6 (evenMask 217) (s38763,get4 s38763 0) p38763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7399,(R u1 Z3 1)⟩,⟨(R u84 Z891 84),Z4830,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z6422,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z269 u14 14),Z3881,(R Z7649 u28 28),(R Z269 u14 14)⟩,⟨Z1105,Z5213,Z1105,Z1105⟩,⟨(R u117 Z1914 117),Z5620,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2843,Z6787,Z2843,Z2843⟩⟩,⟨⟨Z493,Z4363,Z493,Z493⟩,⟨(R Z1362 u28 28),Z5298,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2131,Z5725,Z2131,Z2131⟩,⟨(R (R Z3121 u108 108) u116 116),Z6905,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z687 78),Z4655,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1558,Z5417,Z1558,Z1558⟩,⟨(R (R Z2318 u46 46) u61 61),Z5868,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,Z7182,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3718,Z7439,(R u65 Z23 65)⟩,⟨Z917,Z4851,Z917,Z917⟩,⟨Z1788,Z5543,Z1788,Z1788⟩,⟨(R u54 Z2573 54),(R Z6566 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4025,(R (R Z7739 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1961,Z5653,Z1961,Z1961⟩,⟨(R u57 Z2939 57),(R Z6819 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z546,Z4443,Z546,Z546⟩,⟨Z1393,Z5340,Z1393,Z1393⟩,⟨(R u44 Z2195 44),Z5756,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3245,(R Z6936 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4773,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1614,Z5438,Z1614,Z1614⟩,⟨(R u126 Z2382 126),(R Z6062 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3475,(R Z7225 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,Z7507,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z4871,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z5571,Z1822,Z1822⟩,⟨Z2632,Z6716,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z4221,(R Z7789 u116 116),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5256,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),Z5673,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6847 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z580,Z4523,Z580,Z580⟩,⟨(R u84 Z1438 84),Z5363,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2239 u108 108),Z5788,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3318,(R Z6980 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4791,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u1 Z1674 1),Z5463,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2418,Z6182,Z2418,Z2418⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3835,(R Z7590 u28 28),(R Z162 u20 20)⟩,⟨Z1054,Z4903,Z1054,Z1054⟩,⟨(R u44 Z1838 44),Z5600,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6755,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z467 78),Z4283,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1296,Z5276,Z1296,Z1296⟩,⟨(R u57 Z2089 57),Z5700,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6886,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4587,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1497 u125 125),Z5388,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2256 44),Z5817,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3372,(R Z7025 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4811,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1733,Z5488,Z1733,Z1733⟩,⟨Z2463,(R Z6310 u28 28),Z2463,Z2463⟩,⟨Z3595,Z7315,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,Z7405,(R u1 Z7 1)⟩,⟨Z897,Z4836,Z897,Z897⟩,⟨Z1758,Z5525,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6458,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z3886,Z7679,Z292⟩,⟨Z1114,Z5217,Z1114,Z1114⟩,⟨(R u54 Z1927 54),Z5626,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6795,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R Z518 u15 15),Z4379,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1366 u28 28),Z5306,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5732,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z6911,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4675,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1580,Z5422,Z1580,Z1580⟩,⟨Z2323,Z5966,Z2323,Z2323⟩,⟨Z3427,(R Z7192 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3733,Z7458,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z940 u20 20),Z4857,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,Z5550,Z1794,Z1794⟩,⟨(R (R Z2607 u116 116) u118 118),Z6602,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z339 7),Z4047,(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨Z1182,Z5239,Z1182,Z1182⟩,⟨(R Z1973 u118 118),Z5657,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z6824,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,Z4463,Z551,Z551⟩,⟨Z1424,Z5344,Z1424,Z1424⟩,⟨Z2204,Z5762,Z2204,Z2204⟩,⟨(R Z3260 u125 125),(R Z6961 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4777,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1643,Z5445,Z1643,Z1643⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6078,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3501,Z7232,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,Z7517,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z4877,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1826 44),Z5580,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2657,(R Z6721 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z424 65),Z4229,(R Z7810 u116 116),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5260,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2041,Z5679,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6856,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z589,Z4535,Z589,Z589⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R u44 Z2244 44),Z5794,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3326,(R Z6995 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z794 79),Z4797,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1695 65),Z5467,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u79 Z2431 79),Z6202,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3564,(R Z7290 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,(R (R Z7595 u28 28) u116 116),(R Z166 u20 20)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5197,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1857,Z5606,Z1857,Z1857⟩,⟨(R u117 Z2758 117),(R Z6762 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4295,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5280,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z5709,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),Z6890,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4599,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 Z1533 126),Z5392,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2260 44),Z5826,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3378,(R Z7043 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),Z4815,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z5497,Z1738,Z1738⟩,⟨Z2488,Z6338,Z2488,Z2488⟩,⟨Z3615,Z7337,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z7421 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z4840,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6522,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3999,Z7700,(R u7 Z303 7)⟩,⟨(R Z1127 u118 118),Z5223,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1934 54),Z5636,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 Z2913 120),Z6800,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u79 Z525 79),Z4399,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1375,Z5320,Z1375,Z1375⟩,⟨(R Z2185 u108 108),Z5738,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6919,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z699 78),Z4703,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1586,Z5426,Z1586,Z1586⟩,⟨Z2339,Z5986,Z2339,Z2339⟩,⟨Z3443,Z7204,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z7481 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z4861,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5557,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z343 7),Z4203,(R (R Z7761 u28 28) u116 116),(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),Z5246,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1981 7),Z5663,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6833,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4477,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1428 84),Z5352,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2228,Z5769,Z2228,Z2228⟩,⟨(R u126 Z3293 126),Z6968,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 Z754 79),Z4783,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,Z5452,Z1655,Z1655⟩,⟨Z2401,Z6110,Z2401,Z2401⟩,⟨Z3517,Z7242,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z7533,(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4884,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1830,Z5589,Z1830,Z1830⟩,⟨(R Z2662 u116 116),(R Z6738 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4251,(R Z7846 u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5266,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u56 56),Z5686,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z6864,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4555,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5375,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2248 44),Z5800,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨Z803,Z4801,Z803,Z803⟩,⟨(R u65 Z1703 65),Z5473,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z6242,Z2439,Z2439⟩,⟨Z3572,Z7296,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3861,Z7615,(R u84 Z187 84)⟩,⟨(R u54 Z1080 54),Z5202,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5610,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6774,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z479 78),Z4319,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1328,Z5286,Z1328,Z1328⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6894,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,Z4621,Z644,Z644⟩,⟨(R u126 Z1541 126),Z5398,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2264 44),Z5841,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3385,(R Z7085 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z859,Z4819,Z859,Z859⟩,⟨Z1743,Z5508,Z1743,Z1743⟩,⟨(R Z2501 u108 108),Z6366,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3620,Z7342,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z7432 u116 116),(R u1 Z17 1)⟩,⟨Z908,Z4847,Z908,Z908⟩,⟨Z1767,Z5536,Z1767,Z1767⟩,⟨Z2564,(R Z6542 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z310 7),Z4011,Z7724,(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),Z5228,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,Z5642,Z1951,Z1951⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6811,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z532 79),Z4427,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1389,Z5329,Z1389,Z1389⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R (R Z3233 u61 61) u64 64),Z6926,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4769,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u79 Z1595 79),Z5433,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2346 u125 125),Z6002,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z7209,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7501,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z4867,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,Z5564,Z1818,Z1818⟩,⟨Z2620,(R Z6682 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z4213,(R Z7774 u116 116),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5250,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1990 7),Z5667,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,Z4495,Z574,Z574⟩,⟨Z1432,Z5357,Z1432,Z1432⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨(R u126 Z3303 126),Z6973,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z778,Z4787,Z778,Z778⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨Z2409,Z6142,Z2409,Z2409⟩,⟨Z3525,(R (R Z7255 u28 28) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1028,Z4892,Z1028,Z1028⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨Z2668,Z6750,Z2668,Z2668⟩⟩,⟨⟨Z450,Z4267,Z450,Z450⟩,⟨(R u121 Z1279 121),Z5270,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2073 120),Z5692,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3031 57),(R Z6881 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4565,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1485,Z5382,Z1485,Z1485⟩,⟨(R u44 Z2252 44),Z5806,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3353,Z7019,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4805,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z5479,Z1723,Z1723⟩,⟨(R Z2448 u103 103),Z6262,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3579,(R Z7305 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7638,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1089 54),Z5209,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1893,Z5616,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6781,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z484 78),Z4339,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1339,Z5292,Z1339,Z1339⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6899 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4643,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5406,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨Z3412,(R Z7132 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z881,Z4825,Z881,Z881⟩,⟨Z1750,Z5512,Z1750,Z1750⟩,⟨(R Z2505 u108 108),Z6406,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3637,(R Z7356 u28 28),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7400,(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z4831,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z5521,Z1755,Z1755⟩,⟨(R Z2530 u53 53),Z6438,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨Z270,Z3882,Z7652,Z270⟩,⟨Z1107,Z5214,Z1107,Z1107⟩,⟨(R (R Z1919 u69 69) u103 103),Z5623,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6788,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z503,Z4367,Z503,Z503⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z5726,Z2136,Z2136⟩,⟨(R (R Z3123 u108 108) u116 116),Z6906,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z689 78),Z4665,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1560,Z5419,Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z5954,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7188,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z7454,(R u65 Z31 65)⟩,⟨Z932,Z4852,Z932,Z932⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨Z2576,Z6570,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z336 7),Z4027,(R Z7741 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5236,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z6820,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,Z4445,Z547,Z547⟩,⟨Z1421,Z5341,Z1421,Z1421⟩,⟨(R u44 Z2196 44),Z5759,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3257,Z6945,Z3257,Z3257⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4774,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6066,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3491,Z7227,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7513,(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z4874,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1823 44),Z5575,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2634,Z6717,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R Z7794 u116 116),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5257,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),Z5674,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6848,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z583,Z4525,Z583,Z583⟩,⟨Z1439,Z5364,Z1439,Z1439⟩,⟨(R Z2240 u108 108),Z5789,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4792,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u65 Z1689 65),Z5464,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u15 15),Z6190,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3547,(R Z7276 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z163,Z3837,(R Z7591 u28 28),Z163⟩,⟨(R u117 Z1056 117),Z5194,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1845,Z5601,Z1845,Z1845⟩,⟨(R Z2690 u20 20),Z6757,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z469,Z4285,Z469,Z469⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5277,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),Z5701,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6887,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4591,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1498 u125 125),Z5389,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2257 44),Z5821,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3373,Z7035,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4812,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z5489,Z1734,Z1734⟩,⟨(R u44 Z2472 44),Z6314,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3596,(R Z7322 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R Z7413 u28 28),(R u1 Z9 1)⟩,⟨(R u84 Z901 84),Z4837,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,Z5526,Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z6494 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3983,(R Z7688 u28 28),(R u78 Z293 78)⟩,⟨(R Z1124 u118 118),Z5220,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1928,Z5630,Z1928,Z1928⟩,⟨(R u120 Z2856 120),(R Z6796 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z519 u15 15),Z4383,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1368,Z5312,Z1368,Z1368⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6914,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4685,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u79 Z1582 79),Z5423,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2330,Z5970,Z2330,Z2330⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7459 u116 116),Z35⟩,⟨(R Z942 u20 20),Z4858,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1799,Z5552,Z1799,Z1799⟩,⟨(R (R Z2608 u116 116) u118 118),Z6610,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4191,(R Z7751 u28 28),(R u7 Z340 7)⟩,⟨Z1196,Z5240,Z1196,Z1196⟩,⟨(R Z1974 u118 118),Z5658,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6827 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u44 Z553 44),Z4467,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1425 84),Z5345,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2207,Z5766,Z2207,Z2207⟩,⟨(R Z3261 u125 125),Z6962,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4778,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1649,Z5447,Z1649,Z1649⟩,⟨(R u126 Z2391 126),Z6082,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z7233,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7522 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),Z4878,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z1827 44),Z5586,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2658,Z6722,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z4231,(R Z7825 u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5261,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,Z5680,Z2052,Z2052⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R Z594 u108 108),Z4545,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1461,Z5371,Z1461,Z1461⟩,⟨(R u44 Z2245 44),Z5795,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3327,(R Z6998 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z796 78),Z4798,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1698 65),Z5468,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,Z6206,Z2433,Z2433⟩,⟨Z3566,Z7293,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3858,(R Z7596 u28 28),(R u84 Z181 84)⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨(R (R Z1865 u108 108) u116 116),Z5607,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u117 Z2761 117),Z6764,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z476,Z4307,Z476,Z476⟩,⟨Z1317,Z5283,Z1317,Z1317⟩,⟨(R u57 Z2100 57),Z5710,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3056 121),(R Z6891 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4603,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u126 Z1535 126),Z5395,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2261 44),Z5827,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3380,(R Z7051 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),Z4816,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,Z5498,Z1739,Z1739⟩,⟨Z2489,(R Z6342 u116 116),Z2489,Z2489⟩,⟨Z3616,Z7338,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7424 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z4842,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,Z5533,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6526 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4001,(R Z7703 u116 116),(R u7 Z305 7)⟩,⟨(R Z1128 u118 118),Z5224,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1937,Z5637,Z1937,Z1937⟩,⟨(R u120 Z2914 120),Z6801,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u79 Z526 79),Z4403,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1381,Z5321,Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z5741,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z700 78),Z4707,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u79 Z1589 79),Z5429,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2342 u125 125),(R Z5990 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R Z7205 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7488 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z4862,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1815 u67 67),Z5558,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2614,(R Z6646 u116 116),Z2614,Z2614⟩⟩,⟨⟨(R u7 Z344 7),Z4205,(R (R Z7766 u28 28) u116 116),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5247,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z5664,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z6837 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4479,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1429 84),Z5353,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨(R u126 Z3294 126),(R Z6969 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z758,Z4784,Z758,Z758⟩,⟨Z1656,Z5453,Z1656,Z1656⟩,⟨Z2402,Z6114,Z2402,Z2402⟩,⟨Z3519,Z7243,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,Z7534,(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4887,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,Z5591,Z1831,Z1831⟩,⟨(R Z2663 u116 116),(R Z6746 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z436,Z4255,(R Z7852 u116 116),Z436⟩,⟨(R u121 Z1274 121),Z5267,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,Z5687,Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z6867 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4559,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5376,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2249 44),Z5801,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3341,Z7006,Z3341,Z3341⟩⟩,⟨⟨Z811,Z4802,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5474,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u79 Z2440 79),Z6250,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3574,Z7298,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3862,(R Z7630 u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨Z1082,Z5206,Z1082,Z1082⟩,⟨(R (R Z1870 u108 108) u116 116),Z5611,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6776,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z481,Z4323,Z481,Z481⟩,⟨Z1331,Z5287,Z1331,Z1331⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z6895,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4623,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5401,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u44 Z2266 44),Z5842,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z864,Z4820,Z864,Z864⟩,⟨Z1744,Z5509,Z1744,Z1744⟩,⟨(R Z2502 u108 108),Z6378,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3632,Z7348,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7434 u28 28),(R u1 Z18 1)⟩,⟨Z909,Z4848,Z909,Z909⟩,⟨Z1770,Z5540,Z1770,Z1770⟩,⟨(R u54 Z2567 54),(R Z6550 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z312 7),Z4017,(R Z7730 u116 116),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5229,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6816 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z535,Z4431,Z535,Z535⟩,⟨Z1390,Z5333,Z1390,Z1390⟩,⟨(R u44 Z2191 44),Z5753,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6929,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4770,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u79 Z1598 79),Z5434,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2347 u125 125),Z6010,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3470,Z7210,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7503,(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4868,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,Z5566,Z1819,Z1819⟩,⟨Z2623,(R Z6702 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z396 1),Z4215,Z7779,(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),Z5251,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1992 7),Z5670,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6843 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,Z4511,Z575,Z575⟩,⟨(R u84 Z1434 84),Z5358,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2236 u108 108),Z5778,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6975,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z4788,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z5458,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,(R Z6162 u116 116),Z2412,Z2412⟩,⟨Z3528,Z7258,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z4893,Z1044,Z1044⟩,⟨(R u44 Z1835 44),Z5597,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,Z6752,Z2669,Z2669⟩⟩,⟨⟨Z456,Z4271,Z456,Z456⟩,⟨(R u121 Z1280 121),Z5271,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5693,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3032 57),(R Z6883 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4567,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1487,Z5383,Z1487,Z1487⟩,⟨(R u44 Z2253 44),Z5809,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,(R Z7020 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),Z4806,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z5480,Z1724,Z1724⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R Z7643 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),Z5210,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1894 u53 53),Z5617,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6783 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z485 78),Z4343,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1340,Z5293,Z1340,Z1340⟩,⟨(R u121 Z2125 121),Z5720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6900,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4647,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨Z2308,Z5855,Z2308,Z2308⟩,⟨Z3413,(R Z7143 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z882,Z4826,Z882,Z882⟩,⟨Z1751,Z5514,Z1751,Z1751⟩,⟨(R Z2506 u108 108),(R Z6410 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3641,Z7364,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7401 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z4832,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z5522,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z6442 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3883,Z7655,(R u78 Z290 78)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨Z1924,Z5624,Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6791 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z514 u15 15),Z4371,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1364 u28 28),Z5302,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2140 44),Z5730,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3200 126),(R Z6907 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4667,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1566,Z5420,Z1566,Z1566⟩,⟨(R (R Z2320 u46 46) u61 61),Z5958,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7455,(R u65 Z32 65)⟩,⟨Z935,Z4853,Z935,Z935⟩,⟨Z1790,Z5545,Z1790,Z1790⟩,⟨(R Z2584 u58 58),Z6590,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4031,(R Z7743 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1965,Z5655,Z1965,Z1965⟩,⟨(R u57 Z2941 57),Z6821,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,Z4447,Z548,Z548⟩,⟨(R u84 Z1422 84),Z5342,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2198 44),Z5760,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3258 u125 125),Z6947,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4775,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5443,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z6070,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z7229,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,Z7514,(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),Z4875,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1824,Z5576,Z1824,Z1824⟩,⟨Z2635,Z6719,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z4225,Z7798,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5258,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6849,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z584,Z4527,Z584,Z584⟩,⟨(R u84 Z1440 84),Z5365,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2241,Z5790,Z2241,Z2241⟩,⟨Z3321,Z6987,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4793,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u65 Z1692 65),Z5465,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z6194 u28 28),Z2428,Z2428⟩,⟨Z3550,Z7277,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3840,(R Z7592 u28 28),(R Z164 u20 20)⟩,⟨(R u117 Z1058 117),Z5195,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1848,Z5602,Z1848,Z1848⟩,⟨(R (R Z2692 u20 20) u56 56),Z6758,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z470,Z4287,Z470,Z470⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5278,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6888,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4593,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1499 u125 125),Z5390,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2258 44),Z5822,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3375,(R Z7036 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),Z4813,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z5492,Z1735,Z1735⟩,⟨(R (R Z2478 u46 46) u64 64),Z6318,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3613,Z7335,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3675,Z7414,(R u1 Z10 1)⟩,⟨(R u84 Z902 84),Z4838,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z5530,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6498,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3991,(R (R Z7695 u28 28) u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1125 u118 118),Z5221,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1930 54),Z5632,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u117 Z2862 117),Z6797,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z522,Z4387,Z522,Z522⟩,⟨Z1369,Z5314,Z1369,Z1369⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z6916,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4687,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1583,Z5424,Z1583,Z1583⟩,⟨Z2332,Z5974,Z2332,Z2332⟩,⟨Z3430,(R Z7200 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7462,(R u1 Z36 1)⟩,⟨Z943,Z4859,Z943,Z943⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨(R Z2611 u118 118),Z6618,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z341 7),Z4195,(R (R Z7752 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z5241,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1975 u118 118),Z5661,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),Z6830,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4469,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1426,Z5346,Z1426,Z1426⟩,⟨Z2215,Z5767,Z2215,Z2215⟩,⟨(R u126 Z3291 126),Z6964,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4779,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1653,Z5448,Z1653,Z1653⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6094 u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3505,Z7235,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R (R Z7529 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4882,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1828,Z5587,Z1828,Z1828⟩,⟨(R Z2660 u116 116),Z6731,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4235,(R Z7830 u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5262,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u56 56),Z5681,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3019 57),Z6858,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4547,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5372,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2246 44),Z5796,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3328,(R (R Z6999 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z797 78),Z4799,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),Z5471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2434 79),Z6222,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3568,Z7294,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z182,Z3859,Z7598,Z182⟩,⟨Z1077,Z5200,Z1077,Z1077⟩,⟨(R Z1867 u116 116),Z5608,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2764 117),Z6765,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u78 Z477 78),Z4311,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1325,Z5284,Z1325,Z1325⟩,⟨(R u57 Z2102 57),Z5711,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3057 121),Z6892,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4615,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5396,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u44 Z2262 44),Z5837,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3382,Z7056,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4817,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z5501,Z1740,Z1740⟩,⟨Z2495,Z6350,Z2495,Z2495⟩,⟨Z3618,Z7340,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,Z7426,(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z4843,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,Z5534,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6534 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4003,Z7707,(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5225,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u54 Z1943 54),Z5638,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u120 Z2924 120),(R Z6808 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z529,Z4415,Z529,Z529⟩,⟨Z1387,Z5325,Z1387,Z1387⟩,⟨Z2187,Z5742,Z2187,Z2187⟩,⟨Z3231,(R Z6922 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z701 78),Z4731,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u79 Z1591 79),Z5431,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2344 u125 125),Z5994,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,Z7206,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,(R Z7491 u28 28),(R u1 Z40 1)⟩,⟨Z958,Z4863,Z958,Z958⟩,⟨(R (R Z1816 u67 67) u103 103),Z5560,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2617,Z6650,Z2617,Z2617⟩⟩,⟨⟨Z387,Z4207,(R (R Z7768 u28 28) u116 116),Z387⟩,⟨(R (R Z1208 u20 20) u56 56),Z5248,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1986 7),Z5665,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z6839 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4489,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1430,Z5354,Z1430,Z1430⟩,⟨Z2232,Z5773,Z2232,Z2232⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6971,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z775,Z4785,Z775,Z775⟩,⟨Z1657,Z5454,Z1657,Z1657⟩,⟨Z2404,(R Z6130 u28 28),Z2404,Z2404⟩,⟨Z3522,(R Z7246 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,Z7540,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4888,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1832 44),Z5592,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2664 u116 116),Z6748,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z440,Z4259,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5268,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2068 120),Z5688,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,Z4561,Z599,Z599⟩,⟨Z1475,Z5377,Z1475,Z1475⟩,⟨(R u44 Z2250 44),Z5802,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3351,(R Z7007 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4803,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5475,Z1706,Z1706⟩,⟨(R u79 Z2443 79),(R Z6254 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3575,Z7301,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,Z7631,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1083 54),Z5207,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6777 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z482,Z4327,Z482,Z482⟩,⟨Z1336,Z5290,Z1336,Z1336⟩,⟨(R u121 Z2119 121),Z5717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3069,Z6896,Z3069,Z3069⟩⟩,⟨⟨(R u78 Z680 78),Z4627,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1544 126),Z5402,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2267 44),Z5845,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3388,(R Z7108 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z869,Z4821,Z869,Z869⟩,⟨Z1746,Z5510,Z1746,Z1746⟩,⟨(R Z2503 u108 108),Z6390,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3633,Z7350,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7436,(R u65 Z21 65)⟩,⟨Z910,Z4849,Z910,Z910⟩,⟨Z1773,Z5541,Z1773,Z1773⟩,⟨Z2570,(R Z6558 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z316 7),Z4019,(R Z7734 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z5646,Z1955,Z1955⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6817,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u79 Z538 79),Z4435,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1391,Z5334,Z1391,Z1391⟩,⟨(R u44 Z2193 44),Z5754,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6930 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4771,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1601 u87 87),Z5436,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u126 Z2377 126),Z6018,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7504,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),Z4869,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1820 44),Z5567,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2626,(R Z6710 u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z398 1),Z4217,(R Z7780 u116 116),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5252,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1993 7),Z5671,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,Z4515,Z577,Z577⟩,⟨(R u84 Z1435 84),Z5361,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2237 u108 108),Z5781,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6977,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4789,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1666 1),Z5459,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z6174,Z2413,Z2413⟩,⟨Z3531,(R Z7263 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7588 u28 28),Z141⟩,⟨(R Z1046 u53 53),Z4896,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u44 Z1836 44),Z5598,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2674,Z6753,Z2674,Z2674⟩⟩,⟨⟨Z460,Z4275,Z460,Z460⟩,⟨Z1282,Z5272,Z1282,Z1282⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6884,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4571,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1495 u125 125),Z5384,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2254 44),Z5810,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3357,Z7021,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z828 1),Z4807,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1726,Z5481,Z1726,Z1726⟩,⟨(R u44 Z2459 44),Z6298,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3591,Z7312,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3875,(R Z7646 u28 28),Z247⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z5618,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,Z6784,Z2825,Z2825⟩⟩,⟨⟨Z486,Z4347,Z486,Z486⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u116 116),Z6902,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z684 78),Z4649,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1554,Z5410,Z1554,Z1554⟩,⟨Z2310,Z5856,Z2310,Z2310⟩,⟨Z3415,Z7158,Z3415,Z3415⟩⟩,⟨⟨Z884,Z4828,Z884,Z884⟩,⟨Z1752,Z5515,Z1752,Z1752⟩,⟨Z2507,Z6414,Z2507,Z2507⟩,⟨Z3642,Z7367,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7403,(R u1 Z6 1)⟩,⟨Z895,Z4833,Z895,Z895⟩,⟨Z1757,Z5523,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6446,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3885,(R Z7658 u116 116),(R u78 Z291 78)⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨Z1925,Z5625,Z1925,Z1925⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6794,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R Z515 u15 15),Z4375,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1365 u28 28),Z5305,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2151 44),Z5731,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3202 126),Z6908,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4671,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1571,Z5421,Z1571,Z1571⟩,⟨(R Z2321 u61 61),Z5962,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,Z7456,(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z4854,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1793,Z5549,Z1793,Z1793⟩,⟨Z2596,(R Z6594 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z338 7),Z4043,(R (R Z7746 u28 28) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5238,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u118 118),Z5656,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2946 57),Z6823,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4451,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1423,Z5343,Z1423,Z1423⟩,⟨Z2202,Z5761,Z2202,Z2202⟩,⟨(R Z3259 u125 125),Z6950,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4776,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5444,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6074,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,Z7230,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,Z7516,(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z4876,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨Z2637,Z6720,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R Z7801 u116 116),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),Z5259,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2035,Z5678,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6854 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z586,Z4531,Z586,Z586⟩,⟨Z1443,Z5366,Z1443,Z1443⟩,⟨(R u44 Z2243 44),Z5791,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z6993 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z791 79),Z4794,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,Z6198,Z2430,Z2430⟩,⟨Z3563,Z7280,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3841,(R Z7594 u28 28),(R Z165 u20 20)⟩,⟨(R u117 Z1067 117),Z5196,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1851,Z5603,Z1851,Z1851⟩,⟨(R u117 Z2757 117),Z6759,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4291,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5279,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2097 57),Z5708,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4595,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1530 126),Z5391,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2259 44),Z5823,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3376,Z7038,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z4814,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z5493,Z1736,Z1736⟩,⟨Z2482,Z6326,Z2482,Z2482⟩,⟨Z3614,Z7336,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7416,(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z4839,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,Z5531,Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6502,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3995,Z7697,(R u7 Z302 7)⟩,⟨(R Z1126 u118 118),Z5222,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u120 Z2912 120),Z6798,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z523,Z4391,Z523,Z523⟩,⟨Z1373,Z5315,Z1373,Z1373⟩,⟨(R Z2183 u108 108),Z5737,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),Z6917,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4691,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1585 79),Z5425,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2336,Z5978,Z2336,Z2336⟩,⟨Z3441,Z7203,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R Z7472 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),Z4860,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5554,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6622 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z342 7),Z4199,(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5245,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1976 u118 118),Z5662,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2951 121),Z6831,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z557,Z4473,Z557,Z557⟩,⟨Z1427,Z5350,Z1427,Z1427⟩,⟨Z2226,Z5768,Z2226,Z2226⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6965,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4782,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1654,Z5449,Z1654,Z1654⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6102,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3506,Z7240,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,Z7531,(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4883,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1829 44),Z5588,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2661 u116 116),Z6733,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4247,Z7831,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5263,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u56 56),Z5685,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6861 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4551,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5373,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2247 44),Z5797,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3333,Z7002,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z800 78),Z4800,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1701 65),Z5472,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u79 Z2437 79),(R Z6226 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3570,Z7295,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3860,(R Z7603 u116 116),(R u84 Z183 84)⟩,⟨Z1079,Z5201,Z1079,Z1079⟩,⟨(R (R Z1868 u108 108) u116 116),Z5609,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6768,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z478 78),Z4315,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1326,Z5285,Z1326,Z1326⟩,⟨(R u121 Z2112 121),Z5712,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z6893,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4619,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1539 126),Z5397,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2263 44),Z5838,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3384,(R Z7080 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),Z4818,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5502,Z1741,Z1741⟩,⟨Z2500,(R Z6362 u28 28),Z2500,Z2500⟩,⟨Z3619,(R Z7341 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7428,(R u1 Z16 1)⟩,⟨Z907,Z4844,Z907,Z907⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z4007,Z7718,(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1946 u46 46),Z5641,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6809,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z531 79),Z4419,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1388,Z5328,Z1388,Z1388⟩,⟨(R Z2188 u108 108),Z5745,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6923,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4768,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,Z5432,Z1592,Z1592⟩,⟨(R Z2345 u125 125),Z5998,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,Z7207,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R Z7499 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4866,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5561,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2619,(R Z6666 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),Z4211,Z7769,(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5249,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),Z5666,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z6840 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z573,Z4491,Z573,Z573⟩,⟨(R u84 Z1431 84),Z5356,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2233,Z5774,Z2233,Z2233⟩,⟨(R u126 Z3302 126),(R Z6972 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z777,Z4786,Z777,Z777⟩,⟨Z1658,Z5455,Z1658,Z1658⟩,⟨Z2407,Z6138,Z2407,Z2407⟩,⟨Z3524,(R Z7248 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R Z7550 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4889,Z1023,Z1023⟩,⟨(R u44 Z1833 44),Z5593,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2665,Z6749,Z2665,Z2665⟩⟩,⟨⟨Z443,Z4263,Z443,Z443⟩,⟨(R u121 Z1277 121),Z5269,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2070 120),Z5691,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3030 57),(R Z6876 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z618,Z4563,Z618,Z618⟩,⟨Z1484,Z5380,Z1484,Z1484⟩,⟨(R u44 Z2251 44),Z5805,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3352,Z7016,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4804,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u79 Z2446 79),Z6258,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3577,Z7304,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7635,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5208,Z1088,Z1088⟩,⟨Z1873,Z5615,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6779,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z483 78),Z4331,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1337,Z5291,Z1337,Z1337⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z681 78),Z4631,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5403,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u44 Z2268 44),Z5846,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3390,Z7112,Z3390,Z3390⟩⟩,⟨⟨Z873,Z4824,Z873,Z873⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨Z2504,(R Z6394 u116 116),Z2504,Z2504⟩,⟨Z3635,(R Z7353 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,Z7438,(R u65 Z22 65)⟩,⟨Z915,Z4850,Z915,Z915⟩,⟨Z1787,Z5542,Z1787,Z1787⟩,⟨(R u54 Z2572 54),(R (R Z6562 u28 28) u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4023,(R Z7738 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1143 7),Z5234,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z5652,Z1957,Z1957⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6818,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z543 u67 67),Z4439,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1392,Z5338,Z1392,Z1392⟩,⟨(R u44 Z2194 44),Z5755,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3243,Z6931,Z3243,Z3243⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4772,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u126 Z2380 126),(R Z6022 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7506,(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z4870,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1821,Z5570,Z1821,Z1821⟩,⟨Z2629,Z6713,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z402 1),Z4219,Z7788,(R u1 Z402 1)⟩,⟨Z1235,Z5253,Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z5672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z578,Z4519,Z578,Z578⟩,⟨(R u84 Z1437 84),Z5362,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2238 u108 108),Z5782,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3306 126),Z6979,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z783 u15 15),Z4790,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u1 Z1672 1),Z5462,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,Z6178,Z2415,Z2415⟩,⟨Z3545,Z7272,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,Z3833,(R Z7589 u28 28),Z159⟩,⟨(R Z1049 u53 53),Z4897,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨Z2680,(R Z6754 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z462 u14 14),Z4279,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1288,Z5275,Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z5697,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6885,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4583,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1496 u125 125),Z5385,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2255 44),Z5816,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3359,Z7024,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4808,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨(R u44 Z2461 44),Z6306,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3593,Z7314,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3880,(R Z7647 u28 28),(R Z268 u14 14)⟩,⟨Z1104,Z5212,Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z5619,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2842,Z6785,Z2842,Z2842⟩⟩,⟨⟨Z490,Z4351,Z490,Z490⟩,⟨Z1358,Z5297,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u108 108),Z6903,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z686 78),Z4651,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1557,Z5411,Z1557,Z1557⟩,⟨(R (R Z2316 u46 46) u61 61),Z5862,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,Z7176,Z3417,Z3417⟩⟩,⟨⟨(R Z887 u20 20),Z4829,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7385,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38763 ok38763)
