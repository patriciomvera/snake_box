import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s28721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100060390408199) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 8412697181293080428596) (lf 10805813393) (lf 10805813393)) (node (lf 9445602263833815416992) (lf 6493992579054663139336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023651) (lf 936849887898239002) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 9329115232) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 1080969471201902650) (lf 12416491657) (lf 12416491657)) (node (lf 114362766885004) (lf 7010429357724455305228) (lf 114362766885004) (lf 114362766885004)) (node (lf 3326223) (lf 1044931881579446308) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 8855301932278463594524) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 1035947767908483144) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060489244874) (lf 7231799298206673846292) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424585) (lf 909831590682116158) (lf 3424585) (lf 3424585))) (node (node (lf 85231410240267290920763402) (lf 94564443029548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 5534653800828964536328) (lf 106115288719541) (lf 106115288719541)) (node (lf 131407277777063) (lf 7305604289999667413014) (lf 131407277777063) (lf 131407277777063)) (lf 126452897726475))) (node (node (node (lf 1204359) (lf 119856096297018) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1035926878798266420) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 828755799051681800) (lf 1613893) (lf 1613893)) (node (lf 7986798647) (lf 1044925284241145888) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 131949449314315) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 1026940568519524410) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 8781325796003048243212) (lf 14027448519) (lf 14027448519)) (node (lf 3211553) (lf 936849888703545382) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 8855419025868775440412) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 1026940568519524438) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967062734) (lf 8781370836397368541204) (lf 14967062734) (lf 14967062734)) (node (lf 3490135) (lf 127556906319946) (lf 3490135) (lf 3490135))) (node (node (lf 15944730714125) (lf 1026915279752134700) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 6051198663690790535176) (lf 12953559221) (lf 12953559221)) (node (lf 16040681643) (lf 828753600967917590) (lf 16040681643) (lf 16040681643)) (lf 85770967646236))) (node (node (node (lf 4630683653) (lf 105561169854475) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 981884780365283382) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 999900281473581064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3162371) (lf 855785095008075808) (lf 3162371) (lf 3162371))) (node (node (lf 1302667) (lf 810733699665920028) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 105559559307328) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540187664) (lf 1044923083875680268) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3457325) (lf 8781559997477323096102) (lf 3457325) (lf 3457325))) (node (node (lf 10537312389) (lf 810742495758942252) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 131949851967574) (lf 12282388627) (lf 12282388627)) (node (lf 1876195) (lf 7674638249566820237332) (lf 1876195) (lf 1876195)) (node (lf 3285391) (lf 1044946177378304068) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 819754094670823476) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705583) (lf 6493929528659879837704) (lf 69823216705583) (lf 69823216705583)) (node (lf 16175194343) (lf 7305766419586253045782) (lf 16175194343) (lf 16175194343)) (lf 1026915282100977708))) (node (node (node (lf 1237127) (lf 119855827910746) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 1026920777310273590) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 7674755336560062316552) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 1044942876427452448) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 819740902141902876) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1026926274868412480) (lf 4228243499) (lf 4228243499)) (node (lf 1728709) (lf 8191147079233580695564) (lf 1728709) (lf 1728709)) (node (lf 3522875) (lf 909828291610361904) (lf 3522875) (lf 3522875))) (node (node (lf 10805764233) (lf 981879282807029804) (lf 10805764233) (lf 10805764233)) (node (lf 30239992635415) (lf 1035953265466703968) (lf 30239992635415) (lf 30239992635415)) (node (lf 127558718603460) (lf 8781532965983954173972) (lf 127558718603460) (lf 127558718603460)) (lf 3449251)) (node (node (lf 14966579355) (lf 8486367063997741006900) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 8191047997842755108872) (lf 106115691421881) (lf 106115691421881)) (node (lf 132507191877809) (lf 828750302701420570) (lf 132507191877809) (lf 132507191877809)) (lf 98965375221812)))) (node (node (node (node (lf 548869) (lf 981884783653765174) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 981883683269722164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5570601027) (lf 1044925282630533128) (lf 5570601027) (lf 5570601027)) (node (lf 1859763) (lf 7453376403172240179226) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 1035953267949748324) (lf 1155085) (lf 1155085)) (node (lf 15637881009) (lf 6443040826) (lf 15637881009) (lf 15637881009)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 3277077) (lf 8191210142822503530532) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 85768350007324) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 125351037239368) (lf 62126769446957) (lf 62126769446957)) (node (lf 794715) (lf 1044917586854330388) (lf 794715) (lf 794715)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211))) (node (node (lf 120407194837147) (lf 94566053642284) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 6124949611188743929864) (lf 12953526455) (lf 12953526455)) (node (lf 135805189808295) (lf 6125039690877872898070) (lf 135805189808295) (lf 135805189808295)) (lf 819740897712504839))) (node (node (node (lf 1335443) (lf 125351036928011) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 100060390441014) (lf 29140078338083) (lf 29140078338083)) (node (lf 1614019) (lf 7010555456314998652936) (lf 1614019) (lf 1614019)) (node (lf 25233924214) (lf 7231871362397781671968) (lf 25233924214) (lf 25233924214))) (node (node (lf 647185) (lf 6715389547731715719196) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 125351037239354) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7231817308207136849932) (lf 14966972619) (lf 14966972619)) (node (lf 3227941) (lf 8191210143922015158310) (lf 3227941) (lf 3227941))) (node (node (lf 1243022085866012676) (lf 1035913683048071196) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16174686353) (lf 119855223881814) (lf 16174686353) (lf 16174686353)) (node (lf 14966964382) (lf 828753600833699860) (lf 14966964382) (lf 14966964382)) (node (lf 3318163) (lf 1071971072872398928) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638235) (lf 94566456492076) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058205) (lf 7231790284410349322248) (lf 12685058205) (lf 12685058205)) (node (lf 15973564586) (lf 1044926383081701398) (lf 15973564586) (lf 15973564586)) (lf 810742494416699403))) (node (node (node (lf 11074117765) (lf 5771952139) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 1080963973643829302) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 7305766411889671651336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3227907) (lf 936849888300892192) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 8486313007608072929308) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 105561572573248) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 1044925282898968588) (lf 16174948497) (lf 16174948497)) (node (lf 3309873) (lf 1044931881982099498) (lf 3309873) (lf 3309873))) (node (node (lf 47832446984211) (lf 8855247897879028072492) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347856916) (lf 1080983764853325914) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007363) (lf 891813891221798932) (lf 15504007363) (lf 15504007363)) (node (lf 3408241) (lf 1044946177512521798) (lf 3408241) (lf 3408241))) (node (node (lf 2080595991) (lf 864790088797077556) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 7305586267904576503816) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911023) (lf 1044942875756363798) (lf 16040911023) (lf 16040911023)) (lf 1035922481624170540))) (node (node (node (lf 1188959098322862084) (lf 119855828107354) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508069) (lf 8855464076158700388406) (lf 12416508069) (lf 12416508069)) (node (lf 12175256455500754599946) (lf 1044949471886704648) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3326217) (lf 1044943975939096608) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 981870486714007580) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1026926276613275712) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 936849886958714892) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408193) (lf 7305793455477668479024) (lf 3408193) (lf 3408193))) (node (node (lf 1319061) (lf 94566053527596) (lf 1319061) (lf 1319061)) (node (lf 11437512780695877238806) (lf 126451891093600) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1892455) (lf 1044943975133790228) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 1318945) (lf 98962489540660) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 6493974564656153624584) (lf 106115691389089) (lf 106115691389089)) (node (lf 141303419117745) (lf 7453205266386399789082) (lf 141303419117745) (lf 141303419117745)) (lf 98962489376775)))) (node (node (node (node (lf 548875) (lf 1026920777309929483) (lf 548875) (lf 548875)) (node (lf 6644080675) (lf 98964100350004) (lf 6644080675) (lf 6644080675)) (node (lf 13624713411) (lf 7231871349203642138632) (lf 13624713411) (lf 13624713411)) (node (lf 8523817079) (lf 1044957169676173338) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652997286160605194) (lf 125353386246244) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1044936280432230564) (lf 8053653562) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449747535) (lf 5903633720499123699724) (lf 7449747535) (lf 7449747535)) (node (lf 3277079) (lf 7305676356389798494246) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 85770363273244) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8456503368) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 7010456383720266088468) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 1071964475802632260) (lf 3342667) (lf 3342667))) (node (node (lf 8043492070650799079562) (lf 1035922479141011500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515701) (lf 7231754255613330292744) (lf 1515701) (lf 1515701)) (node (lf 9076870068535266164902) (lf 7453205264187376533526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85768349646855))) (node (node (node (lf 872488965) (lf 8456192011) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 100063611666486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 8191147077034557440008) (lf 15369543813) (lf 15369543813)) (node (lf 2105533) (lf 8781397864592202580000) (lf 2105533) (lf 2105533))) (node (node (lf 647199) (lf 774704904257503260) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 8456503354) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 6272613637970259607564) (lf 16040845519) (lf 16040845519)) (node (lf 3260711) (lf 8781532975879558823974) (lf 3260711) (lf 3260711))) (node (node (lf 10537312403) (lf 8486529180390187106332) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 8053850198) (lf 3959857203) (lf 3959857203)) (node (lf 53332689952801) (lf 7674593213570546450452) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375461) (lf 8191246185913173721150) (lf 3375461) (lf 3375461))) (node (node (lf 103914654638221) (lf 1035922480349102124) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 8191020976244990836744) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129856897071) (lf 7305703369191469744150) (lf 62129856897071) (lf 62129856897071)) (lf 94562832187399))) (node (node (node (lf 13221798021) (lf 9329115208) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 1035927976699150390) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453701) (lf 1044939576281907208) (lf 44535120453701) (lf 44535120453701)) (node (lf 3293443) (lf 7305766425083811184672) (lf 3293443) (lf 3293443))) (node (node (lf 1695919) (lf 819740897981153308) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 1080969471202082880) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151171) (lf 7305658327697637818380) (lf 5839151171) (lf 5839151171)) (node (lf 3473717) (lf 999900283755282474) (lf 3473717) (lf 3473717))) (node (node (lf 84023517546408279781031942) (lf 7084369473998944649260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 8855464095949909688410) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876069) (lf 127555698065428) (lf 1876069) (lf 1876069)) (node (lf 3359091) (lf 1071984267951456326) (lf 3359091) (lf 3359091))) (node (node (lf 6375596055) (lf 1026919677798334516) (lf 6375596055) (lf 6375596055)) (node (lf 105565935485086) (lf 1044917586049024008) (lf 105565935485086) (lf 105565935485086)) (node (lf 202317723713616) (lf 1044943975268007958) (lf 202317723713616) (lf 202317723713616)) (lf 94566053412875))) (node (node (node (lf 1188989885118226438) (lf 119856096591962) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879637129) (lf 1035927978309894198) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 5534689831825006821388) (lf 1663171) (lf 1663171)) (node (lf 3260685) (lf 1044957170078826528) (lf 3260685) (lf 3260685))) (node (node (lf 14026940557) (lf 85769960505372) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 6443155528) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1044939576550342668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195205) (lf 8781532981377116962864) (lf 3195205) (lf 3195205))) (node (node (lf 1515681) (lf 8043645201829859950636) (lf 1515681) (lf 1515681)) (node (lf 105015642742935) (lf 1035953266674679908) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427854647335) (lf 8781559987581718446100) (lf 65427854647335) (lf 65427854647335)) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 98964502806580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744801) (lf 7305631303900850290696) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153054011731607728) (lf 7305658335394219212826) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1026919677798285323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411708939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1026919679140855860) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 8191102041038283653128) (lf 14161600707) (lf 14161600707)) (node (lf 8523800679) (lf 7010501426313609642016) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 126452897874022) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432214152) (lf 125351037157434) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6375989319) (lf 7010438364923710062604) (lf 6375989319) (lf 6375989319)) (node (lf 3195163) (lf 855785095410728998) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 85769960734748) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 125352782102600) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701911) (lf 7305631310497920057364) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260753) (lf 127556637884486) (lf 3260753) (lf 3260753))) (node (node (lf 1286173) (lf 8486484153190006341676) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 1044912088490803208) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16175145189) (lf 6125057705276382412822) (lf 16175145189) (lf 16175145189)) (lf 1026906486007955484))) (node (node (node (lf 1409392645) (lf 105562445103168) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 864791190456238134) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359235) (lf 882806691161735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 1720444884563640382) (lf 7231916398394055458848) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187975) (lf 774704906270769180) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 126451891093562) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 7231844329804901122060) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195179) (lf 1044943976341749798) (lf 3195179) (lf 3195179))) (node (node (lf 1286293) (lf 1035913684658733084) (lf 1286293) (lf 1286293)) (node (lf 12282405043) (lf 1080990361923141718) (lf 12282405043) (lf 12282405043)) (node (lf 6913040483) (lf 828759098391920660) (lf 6913040483) (lf 6913040483)) (node (lf 3539301) (lf 1044957172092092478) (lf 3539301) (lf 3539301))) (node (node (lf 846764701413228684) (lf 819754092120686644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211743) (lf 5903633718300100444168) (lf 35738356211743) (lf 35738356211743)) (node (lf 69826438291503) (lf 936849887629803542) (lf 69826438291503) (lf 69826438291503)) (lf 94564442800135))) (node (node (node (lf 188423) (lf 126450683002891) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 8412697182392592056374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1477224663142154308) (lf 1044942874816839688) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3482023) (lf 8781505950983259668512) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 819740900531290140) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8412697187890150195264) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 828755799320117260) (lf 1728707) (lf 1728707)) (node (lf 3359035) (lf 8781541985277836836906) (lf 3359035) (lf 3359035))) (node (node (lf 100615985488019) (lf 8412535047308448284716) (lf 100615985488019) (lf 100615985488019)) (node (lf 828761849185206420) (lf 1035947769519194202) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 195719848296484) (lf 7305793440084505690132) (lf 195719848296484) (lf 195719848296484)) (lf 3252619)) (node (node (lf 12819112095) (lf 864790090273521716) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 828747002958528520) (lf 35738356162593) (lf 35738356162593)) (node (lf 141303419363561) (lf 1044957169407737878) (lf 141303419363561) (lf 141303419363561)) (lf 98965375107124))) (node (node (node (lf 106507) (lf 126450683084811) (lf 106507) (lf 106507)) (node (lf 15637733513) (lf 105558888153146) (lf 15637733513) (lf 15637733513)) (node (lf 14027415693) (lf 6124985642184786214924) (lf 14027415693) (lf 14027415693)) (node (lf 3211535) (lf 1044928583044513828) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 8043645193033766928412) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8053768264) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1044949472155140108) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 1044943977012838448) (lf 3227975) (lf 3227975))) (node (node (lf 32437673631771) (lf 864785694508711980) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 1080990362460094566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407277777123) (lf 1071984264596013076) (lf 131407277777123) (lf 131407277777123)) (lf 100064618266635)) (node (node (lf 10625756967207516209168) (lf 1035926877187522612) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595545776) (lf 1044923083607244808) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 811091) (lf 7231916395095520575514) (lf 811091) (lf 811091)) (lf 98965107179572))))) (node (node (node (node (node (lf 90117) (lf 100064618414134) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 8486484157588052852788) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 828752500516749320) (lf 1597507) (lf 1597507)) (node (lf 2023635) (lf 127555698114586) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 9060728928) (lf 1269899) (lf 1269899)) (node (lf 15637880997) (lf 105561169854522) (lf 15637880997) (lf 15637880997)) (node (lf 13960298636) (lf 7231790286609372577804) (lf 13960298636) (lf 13960298636)) (node (lf 3178773) (lf 936849888569327652) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 864776898818342940) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 1080983764853276744) (lf 62125695688749) (lf 62125695688749)) (node (lf 122060489244826) (lf 7305586274501646270484) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457353) (lf 936853188446388286) (lf 3457353) (lf 3457353))) (node (node (lf 85232590831888008332066826) (lf 1026915279751938092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 5682227753418909384712) (lf 12416639157) (lf 12416639157)) (node (lf 135805324288199) (lf 7453178242589612261398) (lf 135805324288199) (lf 135805324288199)) (lf 131950455947275))) (node (node (node (lf 1335431) (lf 6442926087) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1080962874669400116) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 7231889363602151653384) (lf 55530236715075) (lf 55530236715075)) (node (lf 7986667575) (lf 6494001599448057430048) (lf 7986667575) (lf 7986667575))) (node (node (lf 139275) (lf 9060728952) (lf 139275) (lf 139275)) (node (lf 11611234467) (lf 1080983764853276730) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 5903651734897633214476) (lf 14966989007) (lf 14966989007)) (node (lf 3244321) (lf 999900283486847014) (lf 3244321) (lf 3244321))) (node (node (lf 29139004465171) (lf 981870488727535644) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 1035947767908483158) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610177917086) (lf 7305649324896429572116) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391835) (lf 1071967774337515594) (lf 3391835) (lf 3391835))) (node (node (lf 1946378261) (lf 1035922479141093420) (lf 1946378261) (lf 1946378261)) (node (lf 12953559213) (lf 6124985639985762959368) (lf 12953559213) (lf 12953559213)) (node (lf 15235375275) (lf 7231871356900223533078) (lf 15235375275) (lf 15235375275)) (lf 85769960259595))) (node (node (node (lf 9463472261) (lf 105562445381696) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 100062001168438) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 127555697967112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3187075) (lf 882806692772347936) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 8043591149838238384156) (lf 1433739) (lf 1433739)) (node (lf 103915460059277) (lf 1026926274868215872) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716473473078771728) (lf 8781370831999322030092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3178801) (lf 8191291208715307974694) (lf 3178801) (lf 3178801))) (node (node (lf 12147990677) (lf 8043591158634331406380) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8456699990) (lf 1482805) (lf 1482805)) (node (lf 15369789635) (lf 1044931880505704468) (lf 15369789635) (lf 15369789635)) (node (lf 3309935) (lf 8191291225207982391364) (lf 3309935) (lf 3309935))) (node (node (lf 2214846487) (lf 8412535051706494795828) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705567) (lf 828744803935240200) (lf 69823216705567) (lf 69823216705567)) (node (lf 16175194319) (lf 8191210135125922136086) (lf 16175194319) (lf 16175194319)) (lf 1026915279751708683))) (node (node (node (lf 1368199) (lf 119856096346202) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 1080963973644025910) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1044946173351772168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3227913) (lf 8781532972581023940640) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 819740902544556060) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 105561170116672) (lf 7449468971) (lf 7449468971)) (node (lf 1728661) (lf 1044931879968833548) (lf 1728661) (lf 1728661)) (node (lf 3309887) (lf 936849889374634032) (lf 3309887) (lf 3309887))) (node (node (lf 1319063) (lf 94564442914860) (lf 1319063) (lf 1319063)) (node (lf 34638307581975) (lf 1080989262411497568) (lf 34638307581975) (lf 34638307581975)) (node (lf 127558718603428) (lf 7453376399873705295892) (lf 127558718603428) (lf 127558718603428)) (lf 3473785)) (node (node (lf 12819095703) (lf 864790092957876276) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 6051252706886319079432) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419314385) (lf 7010483408616565243930) (lf 141303419314385) (lf 141303419314385)) (lf 98961818288139)))) (node (node (node (node (lf 548871) (lf 100064618610742) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 1026919677798645812) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 6494001586253917896712) (lf 5033746499) (lf 5033746499)) (node (lf 1728691) (lf 7674737332057157451802) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 1080989263955099748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637815433) (lf 125351037042746) (lf 15637815433) (lf 15637815433)) (node (lf 5436465227) (lf 8191020978444014092300) (lf 5436465227) (lf 5436465227)) (node (lf 3162391) (lf 8191246171619522560036) (lf 3162391) (lf 3162391))) (node (node (lf 5570224147) (lf 1026906483658915868) (lf 5570224147) (lf 5570224147)) (node (lf 62125695672337) (lf 126450683084872) (lf 62125695672337) (lf 62125695672337)) (node (lf 745501) (lf 8781325800401094754324) (lf 745501) (lf 745501)) (node (lf 3244363) (lf 936856486981271620) (lf 3244363) (lf 3244363))) (node (node (lf 120407060603027) (lf 94566456295468) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515703) (lf 6272523563778688778248) (lf 1515703) (lf 1515703)) (node (lf 9076870068535266394278) (lf 6493974572352735019030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85765799510027))) (node (node (node (lf 1597587) (lf 126450682773515) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 981884780365168694) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 7231916385199915925512) (lf 15369543875) (lf 15369543875)) (node (lf 25233924214) (lf 7305658338692754096160) (lf 25233924214) (lf 25233924214))) (node (node (lf 253963) (lf 774704901707366428) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 126450683084858) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305604284502109274124) (lf 16040714443) (lf 16040714443)) (node (lf 3162407) (lf 7453367402570055188518) (lf 3162407) (lf 3162407))) (node (node (lf 10537312403) (lf 1080949679992864796) (lf 10537312403) (lf 10537312403)) (node (lf 8855301943827497320592) (lf 125351037239382) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610177917086) (lf 7231871355800711905300) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440993) (lf 127558248497246) (lf 3440993) (lf 3440993))) (node (node (lf 86322065875085) (lf 1026915281094344748) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 7305577260705321746440) (lf 12684992669) (lf 12684992669)) (node (lf 15168258218) (lf 7231889371298733047830) (lf 15168258218) (lf 15168258218)) (lf 94567060160556))) (node (node (node (lf 13221601413) (lf 9060483144) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 100063611781174) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 7453340364479616499720) (lf 126457193447558) (lf 126457193447558)) (node (lf 3252619) (lf 999900283084193824) (lf 3252619) (lf 3252619))) (node (node (lf 1695879) (lf 8855247889082935050268) (lf 1695879) (lf 1695879)) (node (lf 846773498580123812) (lf 105559559422016) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131955422773392) (lf 6494001588452941152268) (lf 131955422773392) (lf 131955422773392)) (node (lf 3375413) (lf 891813892698193962) (lf 3375413) (lf 3375413))) (node (node (lf 47832447049751) (lf 810742498980167724) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 119854821277786) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504007331) (lf 909828289731313684) (lf 15504007331) (lf 15504007331)) (node (lf 3441009) (lf 8191291226307494019142) (lf 3441009) (lf 3441009))) (node (node (lf 4228112411) (lf 98960878813236) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 7453160220494521352200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1080995317645164718) (lf 8781532967083465801750) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080958476085460999))) (node (node (node (lf 9740205138888510980100) (lf 119854821228555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 1026920778652483638) (lf 11208532105) (lf 11208532105)) (node (lf 14698537163) (lf 1044957168468213768) (lf 14698537163) (lf 14698537163)) (node (lf 3178765) (lf 7674755349754201849888) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 85768349892636) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 1035933475465379904) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 999900281742016524) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440961) (lf 7453367408067613327408) (lf 3440961) (lf 3440961))) (node (node (lf 1220745) (lf 94566456180780) (lf 1220745) (lf 1220745)) (node (lf 105015777091751) (lf 126452293746784) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029808365639) (lf 8781541973183208931348) (lf 61029808365639) (lf 61029808365639)) (lf 3219847)) (node (node (lf 53330676293663) (lf 1026919677798449204) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744825) (lf 828750301493461000) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153054011731804368) (lf 7305649328194964455450) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 98965106982964)))) (node (node (node (node (lf 286739) (lf 1080963975187660854) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 98964503003188) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 7305658325498614562824) (lf 14161584323) (lf 14161584323)) (node (lf 8121147495) (lf 6125057710773940551712) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 125352379449355) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881714614408) (lf 8456306746) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302214727) (lf 6051207673089068548108) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 981870486714236956) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 1035953265466703944) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332690034775) (lf 6493974571253223391252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178833) (lf 909835988728627270) (lf 3178833) (lf 3178833))) (node (node (lf 981871590655615114) (lf 94566053756972) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581241) (lf 7453115184498247565320) (lf 1581241) (lf 1581241)) (node (lf 9076870067985174806694) (lf 7674566193072293806102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85770967449628))) (node (node (node (lf 1409359877) (lf 105562176553024) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 100064014319670) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 1044931879700398088) (lf 15369543813) (lf 15369543813)) (node (lf 2097340) (lf 828755800662294560) (lf 2097340) (lf 2097340))) (node (node (lf 647215) (lf 8486276978811053899804) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 1080989262411497530) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 6493974566855176880140) (lf 1712209) (lf 1712209)) (node (lf 3309863) (lf 7453376409769309945894) (lf 3309863) (lf 3309863))) (node (node (lf 12147925139) (lf 1026906485001322524) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 8456503382) (lf 3557187603) (lf 3557187603)) (node (lf 6510223393) (lf 1044926382947483668) (lf 6510223393) (lf 6510223393)) (node (lf 3391845) (lf 1044943977952362558) (lf 3391845) (lf 3391845))) (node (node (lf 103914386137229) (lf 1035922480751755308) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244511) (lf 1044916486537379848) (lf 35738356244511) (lf 35738356244511)) (node (lf 69826572574799) (lf 7674638250666331865110) (lf 69826572574799) (lf 69826572574799)) (lf 981879282806915079))) (node (node (node (lf 7231862348606289805445) (lf 9060728904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 100063611895862) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 8781505937789120135176) (lf 40136939708425) (lf 40136939708425)) (node (lf 3318163) (lf 7453340377673756033056) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 7084369465202851627036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 105561170034752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839151123) (lf 7453232280287582666764) (lf 5839151123) (lf 5839151123)) (node (lf 3522869) (lf 127555698245674) (lf 3522869) (lf 3522869))) (node (node (lf 10671546515) (lf 819749695013699628) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 1026940569861783642) (lf 103915996881045) (lf 103915996881045)) (node (lf 195719848542276) (lf 1071957876316946452) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391859) (lf 1044949476315889738) (lf 3391859) (lf 3391859))) (node (node (lf 6375858207) (lf 1035926877187293236) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 8781325793804024987656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 202317723713584) (lf 7674755344256643710998) (lf 202317723713584) (lf 202317723713584)) (lf 94567329153068))) (node (node (node (lf 1122437) (lf 125351037239303) (lf 1122437) (lf 1122437)) (node (lf 15637815463) (lf 1080963974181027894) (lf 15637815463) (lf 15637815463)) (node (lf 1794251) (lf 5682263784414951669772) (lf 1794251) (lf 1794251)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 85770363158556) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 125351037157448) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 8191246158425383026700) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 7453376415266868084784) (lf 3227973) (lf 3227973))) (node (node (lf 1515657) (lf 864785692898099244) (lf 1515657) (lf 1515657)) (node (lf 135802505322647) (lf 1035953267077333092) (lf 135802505322647) (lf 135802505322647)) (node (lf 13208400242012121219142) (lf 1044949472692011028) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408255)) (node (node (lf 10625756967207516225564) (lf 981883680853770292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557105825) (lf 7453205256490795139080) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153054011328954544) (lf 828755800259641370) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 1035926877187244043)))) (node (node (node (node (lf 1106053) (lf 4832313355) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1026919679543509044) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1044926382142177288) (lf 15235342531) (lf 15235342531)) (node (lf 8523800663) (lf 7231862355198526914592) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537246853) (lf 126451891093515) (lf 10537246853) (lf 10537246853)) (node (lf 1400875) (lf 126450683002938) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7305586270103599759372) (lf 7449731143) (lf 7449731143)) (node (lf 3244315) (lf 882806693175001126) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 981870487116922908) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 131949449314376) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701855) (lf 7453205263087864905748) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293521) (lf 1071965575314260038) (lf 3293521) (lf 3293521))) (node (node (lf 18143888236565) (lf 8855419034664868462636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 8781280757807751200776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131957033582820) (lf 6493992586751244533782) (lf 131957033582820) (lf 131957033582820)) (lf 1026906486276390940))) (node (node (node (lf 2483134469) (lf 105562176749632) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8412580088802280210486) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 891813890416492552) (lf 47834058006599) (lf 47834058006599)) (node (lf 1720444884563509310) (lf 7305703374689027883040) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302673) (lf 6715425576528734748700) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 8456699962) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 7305631306099873546252) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244331) (lf 8781541983078813581350) (lf 3244331) (lf 3244331))) (node (node (lf 1220741) (lf 85770363666460) (lf 1220741) (lf 1220741)) (node (lf 12148170915) (lf 126451891093590) (lf 12148170915) (lf 12148170915)) (node (lf 6778806339) (lf 7231916391796985692180) (lf 6778806339) (lf 6778806339)) (node (lf 3359079) (lf 8781650082664010203198) (lf 3359079) (lf 3359079))) (node (node (lf 846763051944411276) (lf 7084369478396991160372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956087) (lf 6051207670890045292552) (lf 69823350956087) (lf 69823350956087)) (node (lf 13503521126143398363182) (lf 999900282413105174) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94567060471852))) (node (node (node (lf 319495) (lf 131950455947350) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 8855419040162426601526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477220814650114056) (lf 7674737322161552801800) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 8412535038512355262492) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 8855419045659984740416) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 1044928581433901068) (lf 1728659) (lf 1728659)) (node (lf 3391803) (lf 1044957170749915178) (lf 3391803) (lf 3391803))) (node (node (lf 819742003734659206) (lf 819749698637578284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846776247694688404) (lf 1080983765390327898) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 128108474425541) (lf 7453367392674450538516) (lf 128108474425541) (lf 128108474425541)) (lf 3375481)) (node (node (lf 14966595743) (lf 8043645206227906461748) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 7231817306008113594376) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507192074449) (lf 1071984264730230806) (lf 132507192074449) (lf 132507192074449)) (lf 864790088797028363))) (node (node (node (lf 221195) (lf 131950455947360) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 981890277923356730) (lf 12416589989) (lf 12416589989)) (node (lf 13624713357) (lf 6272559594774731063308) (lf 13624713357) (lf 13624713357)) (node (lf 3244303) (lf 828759099465662500) (lf 3244303) (lf 3244303))) (node (node (lf 14027071633) (lf 864776896805077020) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 8456421448) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 1044957168736649228) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260743) (lf 7674755358550294872112) (lf 3260743) (lf 3260743))) (node (node (lf 50031738724379) (lf 864785694911365164) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 126452293894246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643271) (lf 5903651740395191353366) (lf 128108608643271) (lf 128108608643271)) (lf 105562176487435)) (node (node (lf 10805829789) (lf 98964100268084) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545760) (lf 8781370829800298774536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 811059) (lf 7305703371390492999706) (lf 811059) (lf 811059)) (lf 98964099989515))))) (node (node (node (node (node (lf 155653) (lf 100060390408203) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 8855419039062914973748) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 7010501413119470108680) (lf 4765294659) (lf 4765294659)) (node (lf 2023603) (lf 1071957876719599642) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 9329164384) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 5771952186) (lf 15637717129) (lf 15637717129)) (node (lf 13557596300) (lf 7305577262904345001996) (lf 13557596300) (lf 13557596300)) (node (lf 3195157) (lf 999900283352629284) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 85767678918684) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 119854821228616) (lf 62126769446959) (lf 62126769446959)) (node (lf 122060489179290) (lf 7453160227091591118868) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490121) (lf 999903583229689918) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897410068490) (lf 1035922479140896812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 5903588682303826657288) (lf 12416639157) (lf 12416639157)) (node (lf 128108608413863) (lf 7674539171474529533974) (lf 128108608413863) (lf 128108608413863)) (lf 9060679691))) (node (node (node (lf 1204363) (lf 6442926091) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1080962875072053300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715013) (lf 7453250292487068925960) (lf 55530236715013) (lf 55530236715013)) (node (lf 16577781943) (lf 828753601639006240) (lf 16577781943) (lf 16577781943))) (node (node (lf 253969) (lf 8456699915) (lf 253969) (lf 253969)) (node (lf 783720904639398026) (lf 119854821228602) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 828747003226963980) (lf 16040730831) (lf 16040730831)) (node (lf 3277089) (lf 127555698212902) (lf 3277089) (lf 3277089))) (node (node (lf 10182836931262867980292) (lf 981870489130188828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 1080983764853276758) (lf 12953460881) (lf 12953460881)) (node (lf 14967062686) (lf 7674584206371291693076) (lf 14967062686) (lf 14967062686)) (node (lf 3277149) (lf 999913478834339920) (lf 3277149) (lf 3277149))) (node (node (lf 18143888187405) (lf 1080958476085887020) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 6493920521460625080328) (lf 12953559197) (lf 12953559197)) (node (lf 15973761226) (lf 7305658333195195957270) (lf 15973761226) (lf 15973761226)) (lf 85771236130844))) (node (node (node (lf 13221568645) (lf 5771952135) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 1026920777310076982) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 1071957875511640072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3195139) (lf 891813892027105312) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 810733701276532764) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1080969471201968192) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 828752500785184780) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211569) (lf 1044957170481479718) (lf 3211569) (lf 3211569))) (node (node (lf 12147925125) (lf 810742497369554988) (lf 12147925125) (lf 12147925125)) (node (lf 29140480991253) (lf 1026940568519573594) (lf 29140480991253) (lf 29140480991253)) (node (lf 15369789603) (lf 8781442893991406600212) (lf 15369789603) (lf 15369789603)) (node (lf 3342703) (lf 1044949475913236548) (lf 3342703) (lf 3342703))) (node (node (lf 4228128799) (lf 8855256909476329340980) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 7010438362724686807048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16175194287) (lf 7305793441184017317910) (lf 16175194287) (lf 16175194287)) (lf 1026915282369413164))) (node (node (node (lf 1630343) (lf 1026940571136852058) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 100063611977782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1486230763019452426) (lf 8781559980984648679432) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3260681) (lf 7674737335355692335136) (lf 3260681) (lf 3260681))) (node (node (lf 3288604689) (lf 864776894657544220) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 105561572769856) (lf 4228243495) (lf 4228243495)) (node (lf 1613973) (lf 891813890684928012) (lf 1613973) (lf 1613973)) (node (lf 3350935) (lf 999900284157935664) (lf 3350935) (lf 3350935))) (node (node (lf 1237129) (lf 1026915279751823404) (lf 1237129) (lf 1237129)) (node (lf 11437512784544503578662) (lf 125352379449440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 125909249589412) (lf 7674737328758622568468) (lf 125909249589412) (lf 125909249589412)) (lf 3506553)) (node (node (lf 14966579351) (lf 98961818452020) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 6125039683181291503624) (lf 106115691421857) (lf 106115691421857)) (node (lf 141303419314353) (lf 7231844337501482516506) (lf 141303419314353) (lf 141303419314353)) (lf 981883680853491723)))) (node (node (node (node (lf 155659) (lf 100062001020939) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 1035926877187604532) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 828753600028393480) (lf 5570617411) (lf 5570617411)) (node (lf 135255098540210) (lf 8191246166121964421146) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9887580933094851559428) (lf 1080989264223535204) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637880969) (lf 126450682888250) (lf 15637880969) (lf 15637880969)) (node (lf 5436465223) (lf 1044916486805815308) (lf 5436465223) (lf 5436465223)) (node (lf 3211543) (lf 1044949473765752868) (lf 3211543) (lf 3211543))) (node (node (lf 10134659219) (lf 1080949679992668188) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 131948912312392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794653) (lf 6493947549655459119124) (lf 794653) (lf 794653)) (node (lf 3260747) (lf 999906881764573252) (lf 3260747) (lf 3260747))) (node (node (lf 120407194820755) (lf 981879282807259180) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 6493884492663606050824) (lf 12953526453) (lf 12953526453)) (node (lf 8781695141208057757862) (lf 7010483406417541988374) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85771235803164))) (node (node (node (lf 1597603) (lf 131948912001035) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 100062001053750) (lf 55528894341157) (lf 55528894341157)) (node (lf 1876165) (lf 7453277314084833198088) (lf 1876165) (lf 1876165)) (node (lf 25233924214) (lf 7674593220167616217120) (lf 25233924214) (lf 25233924214))) (node (node (lf 385035) (lf 774704902646890524) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 131948912312378) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 6051252709085342334988) (lf 14966972615) (lf 14966972615)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559))) (node (node (lf 1220755) (lf 85769960816668) (lf 1220755) (lf 1220755)) (node (lf 1466419) (lf 126450683084886) (lf 1466419) (lf 1466419)) (node (lf 6510338129) (lf 7305658332095684329492) (lf 6510338129) (lf 6510338129)) (node (lf 3490145) (lf 1071978769453793374) (lf 3490145) (lf 3490145))) (node (node (lf 103914386186381) (lf 1026915281496997932) (lf 103914386186381) (lf 103914386186381)) (node (lf 864795044384964764) (lf 7453151213295266594824) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1957999) (lf 828759098526138390) (lf 1957999) (lf 1957999)) (lf 94561892663307))) (node (node (node (lf 11074183301) (lf 125353654517832) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 100064014434358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457663250566) (lf 7674701293364533772296) (lf 126457663250566) (lf 126457663250566)) (node (lf 3260675) (lf 127555698163744) (lf 3260675) (lf 3260675))) (node (node (lf 1433759) (lf 810733702887145500) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1026926274868330560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 828753600296828940) (lf 1728595) (lf 1728595)) (node (lf 3391797) (lf 909828291207708714) (lf 3391797) (lf 3391797))) (node (node (lf 10256632915856606773254) (lf 810742499382820908) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 119855223930970) (lf 169328347742228) (lf 169328347742228)) (node (lf 1859779) (lf 936849887495585812) (lf 1859779) (lf 1859779)) (node (lf 3457393) (lf 1044949476047454278) (lf 3457393) (lf 3457393))) (node (node (lf 6375596059) (lf 981883680853540916) (lf 6375596059) (lf 6375596059)) (node (lf 105565935550638) (lf 7674521149379438624776) (lf 105565935550638) (lf 105565935550638)) (node (lf 1974385) (lf 7674737329858134196246) (lf 1974385) (lf 1974385)) (lf 1080958477897957420))) (node (node (node (lf 9740205138888510980100) (lf 119856096542810) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 1026920779055136822) (lf 15637733541) (lf 15637733541)) (node (lf 1695947) (lf 8781650052977196253192) (lf 1695947) (lf 1695947)) (node (lf 3195149) (lf 1044949473497317408) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 1026906483658801180) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 1080969471739166784) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 127555697999884) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522881) (lf 7674728336952530599984) (lf 3522881) (lf 3522881))) (node (node (lf 1515669) (lf 864785691287486508) (lf 1515669) (lf 1515669)) (node (lf 105015642841255) (lf 131949851967584) (lf 105015642841255) (lf 105015642841255)) (node (lf 61029808365607) (lf 7674755343157132083220) (lf 61029808365607) (lf 61029808365607)) (lf 3416479)) (node (node (lf 53330676293661) (lf 1080962874132201524) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 7010483398720960593928) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153054011731804336) (lf 828753601236353050) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 98962489376779)))) (node (node (node (node (lf 548883) (lf 100064618807350) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 8486529193584326639668) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 7453232278088559411208) (lf 15235326147) (lf 15235326147)) (node (lf 8121147479) (lf 6493992592248802672672) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537279629) (lf 125353654681700) (lf 10537279629) (lf 10537279629)) (node (lf 1044936279761125512) (lf 119852807929914) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6375989323) (lf 6124994649384040972300) (lf 6375989323) (lf 6375989323)) (node (lf 3326231) (lf 7231916401692590342182) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 1026906483659030556) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1080989262411497544) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 828750302298767380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211601) (lf 936857586492899398) (lf 3211601) (lf 3211601))) (node (node (lf 981870491076804746) (lf 94566456410156) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576050203) (lf 7674476113383164837896) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638257893) (lf 1044923084546768918) (lf 15638257893) (lf 15638257893)) (lf 85768349646859))) (node (node (node (lf 2483101701) (lf 105557948629003) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 864791188845625398) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 8781442887394336833544) (lf 1630279) (lf 1630279)) (node (lf 69826438225983) (lf 1044928582776078368) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 8855211860285916020764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 125352379449402) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750412361) (lf 828750301761896460) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326247) (lf 7674737338654227218470) (lf 3326247) (lf 3326247))) (node (node (lf 10537312389) (lf 1026906485403975708) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 1035953265466703958) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457250336) (lf 8781397857995132813332) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424613) (lf 8191291221909447508030) (lf 3424613) (lf 3424613))) (node (node (lf 720662262378037388) (lf 1080958477025542188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956091) (lf 8781316786604770230280) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826572574767) (lf 882806692101259286) (lf 69826572574767) (lf 69826572574767)) (lf 981879282806915083))) (node (node (node (lf 1105927) (lf 9060483158) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 100064014549046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 7453367386077380771848) (lf 44535120453641) (lf 44535120453641)) (node (lf 3350935) (lf 8191210140623480274976) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 819740898920677404) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 105561572687936) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1044926382410612748) (lf 6107586627) (lf 6107586627)) (node (lf 3359031) (lf 7305766430581369323562) (lf 3359031) (lf 3359031))) (node (node (lf 12282159251) (lf 8043600165833586163756) (lf 12282159251) (lf 12282159251)) (node (lf 846777897163571364) (lf 1026940570264436826) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 195719848542244) (lf 7674701299961603538964) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424627) (lf 1044957173300052048) (lf 3424627) (lf 3424627))) (node (node (lf 10805829787) (lf 1080962874132086836) (lf 10805829787) (lf 10805829787)) (node (lf 105015575691422) (lf 5903651732698609958920) (lf 105015575691422) (lf 105015575691422)) (node (lf 1657386792661942320) (lf 8191291199919214952470) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 819754091852234763))) (node (node (node (lf 1187977) (lf 125353386082400) (lf 1187977) (lf 1187977)) (node (lf 12416508041) (lf 100064014827574) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 5903624713299868942348) (lf 14698504387) (lf 14698504387)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 864776895194464284) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 126450683002952) (lf 12819226795) (lf 12819226795)) (node (lf 6376087579) (lf 1044943974596919308) (lf 6376087579) (lf 6376087579)) (node (lf 3162439) (lf 7674737344151785357360) (lf 3162439) (lf 3162439))) (node (node (lf 828750302433935496) (lf 8412580083304722071596) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 1080989262948466788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13208400242012121219110) (lf 8781587009179482718228) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441023)) (node (node (lf 87046201075363972919820304) (lf 98962489655348) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 7674566185375712411656) (lf 141300197630113) (lf 141300197630113)) (node (lf 974947) (lf 7305676349792728727578) (lf 974947) (lf 974947)) (lf 1080962875676033076)))) (node (node (node (node (lf 1204357) (lf 5771837451) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 8781397851398063046664) (lf 14161633475) (lf 14161633475)) (node (lf 8523800631) (lf 7305649331493499338784) (lf 8523800631) (lf 8523800631))) (node (node (lf 11610988677) (lf 126452293746699) (lf 11610988677) (lf 11610988677)) (node (lf 10994466657705893576714) (lf 8053768250) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 7674521151578461880332) (lf 7449862223) (lf 7449862223)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 8412697168098940895260) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 131949851967560) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451415) (lf 7674566191972782178324) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342673) (lf 936859785516154954) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236557) (lf 981879284820557868) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 5534689829625983565832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16040878283) (lf 7231862349700968775702) (lf 16040878283) (lf 16040878283)) (lf 1035913685262712860))) (node (node (node (lf 4630618117) (lf 1026926277485690944) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 864791192066850870) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 909828288926007304) (lf 56630151028807) (lf 56630151028807)) (node (lf 17248952513) (lf 7674638256163890004000) (lf 17248952513) (lf 17248952513))) (node (node (lf 1433745) (lf 810733698726395932) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 105558888218688) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843385361) (lf 7453205258689818394636) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260715) (lf 7674755353052736733222) (lf 3260715) (lf 3260715))) (node (node (lf 1482901) (lf 6715425585324827770924) (lf 1482901) (lf 1482901)) (node (lf 12148170899) (lf 126452293746774) (lf 12148170899) (lf 12148170899)) (node (lf 6778806307) (lf 7305703368091958116372) (lf 6778806307) (lf 6778806307)) (node (lf 3457383) (lf 8191246189211708604484) (lf 3457383) (lf 3457383))) (node (node (lf 846764701413179532) (lf 819754093060210740) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34638576148527) (lf 6124994647185017716744) (lf 34638576148527) (lf 34638576148527)) (node (lf 13503584177088541343790) (lf 127555698081814) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 94564442800139))) (node (node (node (lf 581639) (lf 9060728918) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 981884782378696758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477224663142154248) (lf 8191246156226359771144) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3383707) (lf 7453367399271520305184) (lf 3383707) (lf 3383707))) (node (node (lf 5435957261) (lf 8486322014807327686684) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 981890279936835648) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 828759097855049740) (lf 14698569923) (lf 14698569923)) (node (lf 3440955) (lf 882806693846089776) (lf 3440955) (lf 3440955))) (node (node (lf 10805764245) (lf 864785690750566444) (lf 10805764245) (lf 10805764245)) (node (lf 846777897163456660) (lf 1080983765792981082) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 125909316706469) (lf 7674728321559367811092) (lf 125909316706469) (lf 125909316706469)) (lf 3408249)) (node (node (lf 10671579287) (lf 864790090944610356) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 7453178234893030866952) (lf 175926223028256) (lf 175926223028256)) (node (lf 132507192074417) (lf 6051252716781923729434) (lf 132507192074417) (lf 132507192074417)) (lf 864790093830291508))) (node (node (node (lf 352267) (lf 9060679776) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 105559559241786) (lf 11879620745) (lf 11879620745)) (node (lf 14027366541) (lf 6493920523659648335884) (lf 14027366541) (lf 14027366541)) (node (lf 3260687) (lf 7305703376888051138596) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 8412580074508629049372) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 119853210615880) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 6124994653782087483412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293511) (lf 1044949474571059248) (lf 3293511) (lf 3293511))) (node (node (lf 50031738740763) (lf 94563771940908) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 131949852033136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805726957799) (lf 828747003898052630) (lf 135805726957799) (lf 135805726957799)) (lf 9060401163)) (node (node (lf 106113677910173) (lf 98964502921268) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 6125057697579801018376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 679987) (lf 891813891624452122) (lf 679987) (lf 679987)) (lf 98964502642699))))) (node (node (node (node (node (lf 286725) (lf 100064618528822) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 981883682867068980) (lf 12953329809) (lf 12953329809)) (node (lf 5033730115) (lf 7453223270889304653832) (lf 5033730115) (lf 5033730115)) (node (lf 1859795) (lf 7305793443383040573466) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 1035953265466703883) (lf 1663115) (lf 1663115)) (node (lf 12416589961) (lf 119852807815226) (lf 12416589961) (lf 12416589961)) (node (lf 13960249484) (lf 7453151215494289850380) (lf 13960249484) (lf 13960249484)) (node (lf 3227925) (lf 127555698196516) (lf 3227925) (lf 3227925))) (node (node (lf 5570207763) (lf 981870486714122268) (lf 5570207763) (lf 5570207763)) (node (lf 35737416605713) (lf 119855223881800) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410617757850) (lf 7674521155976508391444) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162443) (lf 127556101013566) (lf 3162443) (lf 3162443))) (node (node (lf 87421711769747) (lf 1080958476085690412) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 6051162634893771505672) (lf 12953526455) (lf 12953526455)) (node (lf 127008828350631) (lf 6051252714582900473878) (lf 127008828350631) (lf 127008828350631)) (lf 810733704162213916))) (node (node (node (lf 1597579) (lf 9328918586) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 98964503199796) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 828759097586614280) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577773750) (lf 7010510433512864399392) (lf 16577773750) (lf 16577773750))) (node (node (lf 385041) (lf 6641602571436743295004) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 119855223881786) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7010456379322219577356) (lf 13893198023) (lf 13893198023)) (node (lf 3326241) (lf 1071957877524906022) (lf 3326241) (lf 3326241))) (node (node (lf 1243008891726479364) (lf 1026906483659112476) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16174817457) (lf 119854821228630) (lf 16174817457) (lf 16174817457)) (node (lf 122610177917086) (lf 6494001592850987663380) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277151) (lf 127557308973136) (lf 3277151) (lf 3277151))) (node (node (lf 2214830101) (lf 94566053838892) (lf 2214830101) (lf 2214830101)) (node (lf 12685058221) (lf 828743704423596040) (lf 12685058221) (lf 12685058221)) (node (lf 15973761194) (lf 7674593214670058078230) (lf 15973761194) (lf 15973761194)) (lf 810742499986800684))) (node (node (node (lf 10000375941) (lf 9060401224) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1035927976699035702) (lf 15369281669) (lf 15369281669)) (node (lf 113263053914246) (lf 7231979435594699227144) (lf 113263053914246) (lf 113263053914246)) (node (lf 3219847) (lf 909828290536620064) (lf 3219847) (lf 3219847))) (node (node (lf 1302663) (lf 8412526031313100505116) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 105561169920064) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948559) (lf 7674584201973245181964) (lf 16174948559) (lf 16174948559)) (node (lf 3244337) (lf 828759099868315690) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 8486313016404165951532) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 1035947767908532314) (lf 169328347856932) (lf 169328347856932)) (node (lf 1892579) (lf 882806691967041556) (lf 1892579) (lf 1892579)) (node (lf 3375473) (lf 1071984267817238596) (lf 3375473) (lf 3375473))) (node (node (lf 6375612447) (lf 819754096684089396) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 7231799291609604079624) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911055) (lf 7674728322658879438870) (lf 16040911055) (lf 16040911055)) (lf 1035922481355735084))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 100064014630966) (lf 11879637157) (lf 11879637157)) (node (lf 1486237360290619402) (lf 8191291192222633558024) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 3293449) (lf 8191246169420499304480) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 85766739279900) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1026926276210622528) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 909828289194442764) (lf 14094467220) (lf 14094467220)) (node (lf 3375425) (lf 127555698294832) (lf 3375425) (lf 3375425))) (node (node (lf 1515671) (lf 1080958476085575724) (lf 1515671) (lf 1515671)) (node (lf 11437512784544503578646) (lf 125352782102624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 127558718357668) (lf 8191246162823429537812) (lf 127558718357668) (lf 127558718357668)) (lf 3539321)) (node (node (lf 14966841503) (lf 981883680853655604) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 6272613635771236352008) (lf 106115691389105) (lf 106115691389105)) (node (lf 132506789224625) (lf 7305631313796454940698) (lf 132506789224625) (lf 132506789224625)) (lf 981883684142137396)))) (node (node (node (node (lf 286731) (lf 100064887046198) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1080962874132398132) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 7010510420318724866056) (lf 13356277955) (lf 13356277955)) (node (lf 2023543) (lf 1044943975536443418) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 125352379449351) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 828759099600830600) (lf 131948912115770) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 8781316788803793485836) (lf 6376005711) (lf 6376005711)) (node (lf 3227927) (lf 828755801064947750) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 85769960620060) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 8053850184) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 191321466421276) (lf 828747003763834900) (lf 191321466421276) (lf 191321466421276)) (node (lf 3293515) (lf 127556503666756) (lf 3293515) (lf 3293515))) (node (node (lf 711654513434574986) (lf 94564443144236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526453) (lf 828739306377019400) (lf 12953526453) (lf 12953526453)) (node (lf 9076843046387410583718) (lf 7305631311597431685142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 981870490002604060))) (node (node (node (lf 7158066364012550996100) (lf 8053538827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 1026920777309962294) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613957) (lf 7674638242969750470664) (lf 1613957) (lf 1613957)) (node (lf 3080313) (lf 1044926383752790048) (lf 3080313) (lf 3080313))) (node (node (lf 385055) (lf 8043555121041219354652) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 8053850170) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 6125039685380314759180) (lf 16040714439) (lf 16040714439)) (node (lf 3227943) (lf 1044942876830105638) (lf 3227943) (lf 3227943))) (node (node (lf 99516339626131) (lf 85770363469852) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 131948912312406) (lf 3691421747) (lf 3691421747)) (node (lf 6510338081) (lf 7453232284685629177876) (lf 6510338081) (lf 6510338081)) (node (lf 3514795) (lf 130857454469230) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 8855473077860397006892) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 7674512142180183867400) (lf 1564735) (lf 1564735)) (node (lf 69826572574823) (lf 7231916392896497319958) (lf 69826572574823) (lf 69826572574823)) (lf 94567328596012))) (node (node (node (lf 13221666949) (lf 9060679752) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 100062001283126) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 8191210127429340741640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3285391) (lf 1071957877122252832) (lf 3285391) (lf 3285391))) (node (node (lf 1695903) (lf 810733703289798684) (lf 1695903) (lf 1695903)) (node (lf 846773498580123788) (lf 1035933474257289280) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107619411) (lf 7231871351402665394188) (lf 6107619411) (lf 6107619411)) (node (lf 3424565) (lf 936849888971980842) (lf 3424565) (lf 3424565))) (node (node (lf 10256777031044682629126) (lf 819749694074175532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996995749) (lf 8486529214475047567450) (lf 103915996995749) (lf 103915996995749)) (node (lf 1859747) (lf 999900282278887444) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 1044957172628963398) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 98962489425972) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550622) (lf 8191029983444245594120) (lf 105565935550622) (lf 105565935550622)) (node (lf 62129856716849) (lf 8191246163922941165590) (lf 62129856716849) (lf 62129856716849)) (lf 94567060668460))) (node (node (node (lf 1188989884648439812) (lf 119855223881735) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416589991) (lf 1035927977907241014) (lf 12416589991) (lf 12416589991)) (node (lf 14698504387) (lf 1071984263790706696) (lf 14698504387) (lf 14698504387)) (node (lf 3244301) (lf 8781587015776552484896) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 1080949679992553500) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 105561572966464) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 7305766414088694906892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 1044942877501194288) (lf 3547567) (lf 3547567))) (node (node (lf 1319049) (lf 864785692227010604) (lf 1319049) (lf 1319049)) (node (lf 105015642841239) (lf 8456700000) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029808136231) (lf 1044946174157078548) (lf 61029808136231) (lf 61029808136231)) (lf 3359103)) (node (node (lf 10625612834976808796176) (lf 98964100153396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744817) (lf 7231844327605877866504) (lf 141300197744817) (lf 141300197744817)) (node (lf 1085498367650955440) (lf 7231871359099246788634) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 98965375418420)))) (node (node (node (node (lf 548899) (lf 100063611633675) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 8855464075059188760628) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 7674593206973476683784) (lf 13624729795) (lf 13624729795)) (node (lf 8121147447) (lf 828752502127362080) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 125352782102539) (lf 11611021453) (lf 11611021453)) (node (lf 1044936280432230536) (lf 6443155514) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449731147) (lf 828744804203675660) (lf 7449731147) (lf 7449731147)) (node (lf 3162395) (lf 7305703377987562766374) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 1035913683047989276) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 125352379449416) (lf 12953460911) (lf 12953460911)) (node (lf 53332690034719) (lf 7010483405318030360596) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244369) (lf 999907981276201030) (lf 3244369) (lf 3244369))) (node (node (lf 981871590588432522) (lf 981879283209945132) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814629418) (lf 8190984947447971807240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16175145191) (lf 8781370837496880168982) (lf 16175145191) (lf 16175145191)) (lf 85771235885084))) (node (node (node (lf 4630585349) (lf 105558888153099) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 8043645207327418089526) (lf 15369281699) (lf 15369281699)) (node (lf 47833655337027) (lf 855785093397463048) (lf 47833655337027) (lf 47833655337027)) (node (lf 1720444884563640414) (lf 828759099197227040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187979) (lf 774704905868115996) (lf 1187979) (lf 1187979)) (node (lf 1351106279510409228) (lf 125352782102586) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843434569) (lf 7010483400919983849484) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162411) (lf 8191246172719034187814) (lf 3162411) (lf 3162411))) (node (node (lf 12147990677) (lf 1035913684256079900) (lf 12147990677) (lf 12147990677)) (node (lf 3691405347) (lf 125352379449430) (lf 3691405347) (lf 3691405347)) (node (lf 1859683) (lf 7231889370199221420052) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 1044949475510583358) (lf 3457381) (lf 3457381))) (node (node (lf 846764701413228692) (lf 94566456688684) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211759) (lf 5682272789415183171592) (lf 35738356211759) (lf 35738356211759)) (node (lf 69826438291535) (lf 891813891356016662) (lf 69826438291535) (lf 69826438291535)) (lf 981879286095626284))) (node (node (node (lf 73735) (lf 125353654517846) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 981884780768084022) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 8191237149027105013768) (lf 44535120437257) (lf 44535120437257)) (node (lf 3449251) (lf 1044939577892519968) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 8043600157037493141532) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 981890278326222912) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 8781397853597086302220) (lf 1794259) (lf 1794259)) (node (lf 3522871) (lf 1044943976610185258) (lf 3522871) (lf 3522871))) (node (node (lf 12282224791) (lf 819749696624312364) (lf 12282224791) (lf 12282224791)) (node (lf 846777897163571348) (lf 1035947769116541018) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1603336999258325028) (lf 1044939577087213588) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547)) (node (node (lf 10805829783) (lf 98964502691892) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 6125012661583527231496) (lf 1581121) (lf 1581121)) (node (lf 202317723467824) (lf 1044949472826228758) (lf 202317723467824) (lf 202317723467824)) (lf 98959939239947))) (node (node (node (lf 1138699) (lf 126452897726560) (lf 1138699) (lf 1138699)) (node (lf 15637880999) (lf 105557948629050) (lf 15637880999) (lf 15637880999)) (node (lf 14027415749) (lf 6051198665889813790732) (lf 14027415749) (lf 14027415749)) (node (lf 3162383) (lf 828755800930730020) (lf 3162383) (lf 3162383))) (node (node (lf 14026940553) (lf 864776896133988380) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 131948912230472) (lf 16040452267) (lf 16040452267)) (node (lf 6107586587) (lf 8191291194421656813580) (lf 6107586587) (lf 6107586587)) (node (lf 3211591) (lf 8191246178216592326704) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 8486367059599694495788) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 125352782266468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400238163494748198) (lf 1044957169273520148) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539327)) (node (node (lf 10625756967207516225552) (lf 1026919677798563892) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7121298999747529801888) (lf 8191075019440519381000) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 974899) (lf 828759098794573850) (lf 974899) (lf 974899)) (lf 1080962875944468532)))) (node (node (node (node (lf 1597573) (lf 119852807700491) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1035926878395613236) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 6494019600652427411464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986798679) (lf 7674584212968361459744) (lf 7986798679) (lf 7986798679))) (node (node (lf 11611119757) (lf 131950456012912) (lf 11611119757) (lf 11611119757)) (node (lf 10994520702000933650442) (lf 119853210615866) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 1044917586317459468) (lf 14027448523) (lf 14027448523)) (node (lf 3178785) (lf 909828290939273254) (lf 3178785) (lf 3178785))) (node (node (lf 7748434236364146507923) (lf 8486484144393913319452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8456699976) (lf 16174686381) (lf 16174686381)) (node (lf 105784551419033653416149022) (lf 1044923084412551188) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359063) (lf 999910180299456586) (lf 3359063) (lf 3359063))) (node (node (lf 2214830107) (lf 981879285223211052) (lf 2214830107) (lf 2214830107)) (node (lf 11584834533905444192282) (lf 5903624711100845686792) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16040878251) (lf 7674584207470803320854) (lf 16040878251) (lf 16040878251)) (lf 1035913683047514123))) (node (node (node (lf 2483200005) (lf 1080969472745799744) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 100061330079798) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 936849886690279432) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248944320) (lf 1044931881311010848) (lf 17248944320) (lf 17248944320))) (node (node (lf 1695889) (lf 7084360458003596869660) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 981890277923422272) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 7674566187574735667212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3391789) (lf 1044946175365038118) (lf 3391789) (lf 3391789))) (node (node (lf 99516339626117) (lf 7084360466799689891884) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 131949449314390) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 7453277320681902964756) (lf 15504023779) (lf 15504023779)) (node (lf 3162479) (lf 1044943978355015748) (lf 3162479) (lf 3162479))) (node (node (lf 1302559) (lf 8043600170231632674868) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 6272568599774962565128) (lf 69823216705591) (lf 69823216705591)) (node (lf 110621361578709332299202606) (lf 1071957876451164182) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 94567328907308))) (node (node (node (lf 1122439) (lf 119853210615815) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 981884782781349942) (lf 12282290339) (lf 12282290339)) (node (lf 1477224663142137864) (lf 1044943974328483848) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 8855256896282189807644) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 981890280339488832) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7305703363693911605260) (lf 14698569875) (lf 14698569875)) (node (lf 3473723) (lf 891813893100847152) (lf 3473723) (lf 3473723))) (node (node (lf 1237141) (lf 94562832302124) (lf 1237141) (lf 1237141)) (node (lf 1499191) (lf 119855224127578) (lf 1499191) (lf 1499191)) (node (lf 128108474179749) (lf 1044942875622146068) (lf 128108474179749) (lf 128108474179749)) (lf 3424633)) (node (node (lf 12819095707) (lf 8412580087702768582708) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 7674539163777948139528) (lf 175926222913568) (lf 175926222913568)) (node (lf 141303419363537) (lf 6125039693076896153626) (lf 141303419363537) (lf 141303419363537)) (lf 98965106786356))) (node (node (node (lf 614411) (lf 8053850123) (lf 614411) (lf 614411)) (node (lf 15637815461) (lf 1026926274868150330) (lf 15637815461) (lf 15637815461)) (node (lf 13960298692) (lf 828743704692031500) (lf 13960298692) (lf 13960298692)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 8486367050803601473564) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1026940568519524424) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 828744804740546580) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663))) (node (node (lf 50031738707987) (lf 981879282807144492) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 5460866824533992112136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407277777095) (lf 7010456384819777716246) (lf 131407277777095) (lf 131407277777095)) (lf 9060483083)) (node (node (lf 12953329823) (lf 981883681256456244) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 6272631650169745866760) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1666396739890462770) (lf 909828290133966874) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965375664180))))))
set_option maxRecDepth 524288 in
private def p28721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49a360c74f0d8142ae0709020a1530e8c16546e3874e0b2a35ec50903e1113e032844e8d3b1af434e43ff8e521b8a1fbc3ff0c620fda853c51913191c4637287108d2f1da434b46b384aa194600c86510d654296080814ca147020c0f0909ca143075c069509f82aa047a33ec16b036d095e02d8256816b19f405a4ffb81b23fea84ec0fd2137128c06950998d56023a84bc8d10776239284ac31701a5424e18c80d28d131d04344509188aa4202835c07d205519de05a906b0ced423e37a865e8cab015c03f865520e142361c583768cf3102c231c0b508c619e2845c081010e120a825d04b03ed422620584689fff3ffc05a4fdb85be3f6a800c0fd200141fe37b87098ed61c22800c08505d6034a036c057016a19dc3b4865f00da001c7ee44638ed61c2423146f9816a40040a7467b816a19dc33d87690eb2197c37c907f0881421e38984bea10b018c17680d2a107115c25f5077839601ec83b50818b9e130283fc00900d941f61ec88f4a0f7128c295507986c63fa283bc10906c640aa83ac031011d41c62458057081641c2839c05720e3115422146818d0202d2837c0b50cee1da432f806ca0db015c0a74f7d8a623df2835c7690e261302834c6630e2d419e33b80b4a0cb115425f4fdd9fba095a3a9c76d0ea617fa339c6730d65417e02b905ea0c7198c363506181be01c602b8070a0bf00d4034505d81be0b647f4505b80ae3fd282cc3d90625403629884c49fd3015c80687290d66095400980071fd1403602b86670d2640327ffcfff04b5193e00c80b50c9e1912379c7590de51bfe37286fe8d571aac05a50578cf202d27f6c395016a3fb40c04f7d816a13147be8676a0ab40bc0f7505380ae035c045806b20a3198c337504f876a0f6a826c7730db71db436d504b8d1e1a8a35ec7410d79412638e86e50ce919ce3948672a08f1d7c37546538ca61c72328c7290ca13ee63b987238eda1c8a36ccfb90db11d7e3b0875e8cff19fc05a504586620d227decfbd0db1410e7e38346a083186c28c863aa07f0cc41a3503d83be0f5281dc6d30dde1d9c7b250398c22408a81bc335077e0e620d7c0ed035d197619883990cba1b6281ac4a501a540ce2588526808703ac021474d817603043a65029866240a235cc29d016a193c35c46b78ed21ada818c2130ade0972357c7590d5d40be35186638eb2198a816c19b03dd408602d9020a057016405a900102a140a61a38fb10731409e3b886d8a04b01e4157808ea0473f1c31550078d72401c1885021806601a2336c76b0cd93f5e7eb8310a02301f402d821320220a7480fc6ad203b1dac35c4fff9ffe1aba80dc05b20213fee0e0819d016a0234355c6770ed219aa021c0810086028232ac6ff0ca702d432a86808c871aac35986430ca6197c37e8ffaa03319ec05a4ffb9ff601b280bc0b5088619ec80ac7590df1404e35987290df940461098256a01f102c2758444a01b01a4002814ca017022c18690098cda401e3b586c4a00b021c801c49f01a53ff67fe80b48d1f1d6434750018d1e3ffe3ac867a9ffb19f42c1814c8d93194c3644ffb8012110a7fcc42b0ac106be04081af0e991a2e3b4868a8c9701643254ff780b200d406f8ff580d23f5605a8fd50cbd3fce3a0869c9fcb3f943554ff1839205327f7c7690d551a663b586988deb1da437a4fed8d32193e3b586788c8f060c34c869d0c8e193c33c870d016a002c2314feb8d3e07c20c9c0830325192e08480b50cee19e433d86430c8e192c34f86990d1e07c40c18513029d1a4634887410d613fa60a680691fcf1a2c7f2c7690cbd3f8e3b586849fc3194c3594fdf81ce07ba7eec6b3016a194c33f41978106065a7edc21304a9065e08a81969fb30c347ebc0b50d863f563b486768e9b011c05046598cb21d327b5c42d0ac11b5e0418196879f18447b543cd879e03341e6465b8cb61b5a7d8cfb10db13e9e1d28fa69fa71dbc7dd4fd18c223f343b7c65d0edd3f3e30986289f9b184431d4fad9f5a1b627e5c3311f9318b41a48fc78eba1b363b686cc8caf1d7c32b86eb07b51c7e38f865d8cba1d6c3164fc58c3e10fc2774fc386720d5a7dac1e71f6a0f427e0c12106913efe308862c9f7b19743734fbb8c3a18ea7dcc65d0dce0f727dbc3dd06ce1b9c36ac7710da93ed606885288d9f1b3c1ee86570dd53ece3b78fb18ee21b2a7d7c32f06911d563aa85fe9f5b1dc43ad4fab8ee21c7a7d4c7610d9d3e9e102809503713e9617a82a49f4710b423f4fa188e611fa7cfc6370ba21dbc3b887469f3b18741dd8364857f086415f82a49f370e341d083549f331aac3b486c29f2f02ec05f85269f2b0e8c319444780ca111a7c9c6fb0b071d04348457b8af6160c3064f91818a032c017421d843608743064f8f80ca129c2234f8d8bd617cc1788f8b8962034a7c4c4a31f0f076c2914f858916130a7c1c0b9018e08227c0c4a309953dfe25f86f51efb1da43894f7b85e2172a292c4a10893019420784488a43149406785209ef312842234f77875618ca7bac3a50c653dce10f82a49ee318ac2aa8f6f8eba1cce3b687329edb182c30181dd03be0de27b5c62b0c721d6c7b4c7710edd3d9e30a862c9ecb185c3164f6389b2136c0174f618612175a7afc33507620e5a7aecf3b1e6215bc7544f5b843e0bcc1324f5986120ac27abc43f08b1) (q (ReplayFast.packedGroup 6 0x462604282f501a5461e080810918e5461608d86d6a3071914330518180d2198433687408df3016437c517f80a200ba8bec5490c4a18328bdc407080a3bca107c2d7041e0aa414e5179855e023c804d009062145de0ee811502b545d6256844c90b3129c42c517386720ea41ab517183be0bd41e546eb9f521baa7e9c3bf1fa545be04f81bca2db12c47bd516b8a7215528b0c7290e61227609b835686ab08f41aa489b827a221e1c783568f3f1e7c44d48798962172a42cc417089d20ae36983468f3f22743cf875d1f7d1e7e39186db0e6621e4443879f00f601f442c84e7084220ac1ce88678bf6154a42cc89d00f601fc26684d710ce216427dc51d09f521e68b08878a2d3135c2735167876a0e6a8b0c79f22c145962ed85a4a2c70e3c1ae51618a12219c26b915f885a139a8aec63d064e17b28adc32f07760d9a8acc3a10c65455e19c83588fe711cc283479f8fe61e7a8aac42d0ac91e7e3cf850d10f1452e087818e8fe7050c3f9812122961d7436690451055454e36e8fa9208945462888502a29f11cc280514d8a8a00ba8a5cfbf1139452631e83270801451e17a83d0a28b18f431951438842154a8a0c14109cd44fe2a28543005d44f626b8500a27718b489cd04707b944de0a1835a85670c24159513582da06da899c5410ac544c6198839ca25f0c6c1fc475f8ebe18b2896c335077e0e7a81ec2f5207944ae02d86fd202a3f84894d019001e095a893c07f092e1cba892c08101da034a891c40f088d448607d8208a23f12b40ea84fd0a453e4e0ed80fb21351d5e02c84eb0eae3e4c0a8511d8072016406c911b0ea21a2c335511b834a022a1ffc5470b490f1616d83d90cfe0ffc1e25119806e114c88bc443222b423c0355113a2262fcc06b8cbca227037c06c8b92a223077408a818ea21f046c0c7510d87b2071482a510b839e0d8c0a65109831e064c08e8500a20f0aa41079006a20b079c2945103813e06e285ac54f2169440626b8506a1ff084c16f8395053e1aec35783631fb543f61638632a1f7106c20c860c9fdb01f41708feca1f30ea41aa4fe59fca095a1f9c3f507e618ca85fc3ed217d0a1e1438c3ca1ef144c0f850f5841a417c7f28254a1e70ce41aa50f1833a07ba877c48f0e5d43b603081e301a543ae018845706fa01aa874c3e70795439e2a08560a1cb19ac0464287850e0a2c79050a180c242822f4c5e90c65438e06b803100d1427617781e721391aa60f38f8a8463083c14e86a9046143862e590df8a8e16aa86ec4050881436e2e180d2821b04340ad503583c6018481a50d983e2023433686a0a0ef12c483b4f8b85fa3e2a86bc5410b55435681781f0a1a712b422350d186fa01a2341c331072d0496341869f024a07bc1a386cd0dd20f6a867d0cd01da132a866c5e30c65432e283852aa193197c85550bb821242ea863c127029e1a2c34150c589d605427f5c72f1fd5430e0f39030a183416480c45bd8e4e16f200cc1270d12006285fc1d907a142f61af83caa17714240c150ad843a0932852c66300d5426615380a12123066409350898abe0a5a841c033215941de17e85ca881310242a95075880a110a803c2d7200e0a72390c1b1014117fe39085fea0e70f5c1e5506d8cc601a2833c03320bb42b403450598d0e049a20acfe700d1104e20a84130c19414e0e6872ea0630bf41e946a98d521aea805c0db00760abc805437d8cc219b4046437586ea18141be501384b6404680984428c970734325464780fe191a805c0792015403e03c90989fbb016c7ee4fff80b63ffa32ec6170cb9403607490908cab124c32a464380ba190a7fbc1c31fed1dc607190828edb123c806476b85b641623b4c07f21111d8617290768eb301748184757892a403a3aac07920a51d460e190a48e9f070c8364745838641723a1c48d20e51d0603c90748e7f0b7c808406980ae01a2037c05700dd01ae02b806a830301ec0c0425580b60952047c079011d0a7603e829c830701ec0c1418580f60612221c05d0885022e03c808a88cb01fc232444180ba1102222c05d0889096602d825884bb016c12e425b80b6096a0a8c05902a1053e02c814e829b01640a6446780fe119a046c0790119024603c8090853f01f414f446980fe11a239ec7610ea91c063b087008e6b1d8439a46bf8eda1afa324c7590c911aa63ac86a88d0f1d64343472f8ed2419a320c7690c811c1e3b4873e8ddf1da438346ed8dde1bb2370c6ef0dc11b4e37786d28e5b1cbc39647218e5e1c82382c72f0e091cee3a7873c8e071d3c38147378e9e1cda326c7710c991ca63b8873a8dcb1b943a2471d8dca1c72393c7290e85143e3a0850e8e4b1d0439346a58e821a92322c76b0c891bc63b586f08bff1d5c2ff464d8ea217fa287c7250a1d006632680188c93192400c46458c8a0062320c6410031415606f805720a93f6e02d8fda9fe3042402c8ff0a16f070485b4fa5810a3e9215fc085057d3de60328f78a17303ec7c0426580c60992152c08505493dce0428f7282b701840ad40a1810202820c8c0830321063e041818e832b020c0ca444b80ca112a226c06508993e3e20b8f8e9eb7018c7ad503585fa40d2810c0e50206066c0199020a0ab415403450b780f6040c0cd8180a16b153401750b38c7e18ca858c033215f0384810d021215b1984342c76b0d0a) (ReplayFast.packedGroup 6 0x5c422b80c700ca00840198101244e399c79e84e1113233cc34481990336383423d850103211a2603180651d6e00cc09386890cca417c8558e8b04f63bda44cc1a5231d222e0cc905c90b7216c6f381a11975216e0d2819b195520fe3088636902711cc2d247f980321fd602f8065244e31722b8c4ff0a4d12d604f8486803348a425c84b50ae2227c228845500c2017c0b6817110b61fe4216839307220a241c5883f0fea204c00c8bc1065e46e41ec8bb8803312d425c838b10260e4c41f8437113e18bc3b386ed0eba1b3422a806300be00645f2836307b91fe606580c700be315c3c1c4e709ae148a00cc4b90f060154445839307220e2c41f87f5102607b4197814906920d1c01f822b00311b9610691f4896b12d42b8d227241912d62288455096a12ec25c80cb018e018402f80550ae218f42ec85e50dca1fe444c85291882315c5e78c3109c205b40b8850117622fdc08081c311462e1c63682dd1ff92e1e06480c706be0f4c90048a380be01e423d8b96913313cc031806100be01546068c19177a307460584ff05ba305403f840b08d21c4434081c302e22f9233cc07f0cf122461da8fcc8ff312e425d84b508aa11442b885d90dca032c063805f0a52315c27085028dcb032c063806300c2017c02a852718322f3c63682e70ade1f045f0807b03921b94340457188a2115406580c700be15c461c8c570a4e135c0b684e68f9f0f841e847c7839246c23e0c0c700421b5a3d5c3e107a515c6914845108aa12cc064805f004618cc91983ab07520a9414482830b2e16642f885710f4e18bc3ae87330f821eac60f82ad171a14cc0d88be88f831f1c91887c08f570abc1548b8b036214cc5f347a78f9e1fe411688908ae3017c600805f00c62ff42d687a70eba1dcc31788990ae218dc45147a780be008c1d580c9054a2ffc1d486cd170e1e9c81f87aa970f0aac5c381b10a662f8a91ac6cd068d48ce28687a10c5e10b43ae87990e66165c3ce92318a72154a8e8d1d10c5d48be1b18ffca45b48b45c281a117a948b60d2819b170548ae1168558a453115402f8c41244f032c0638528a31f463c046522580be01e403f8b8f08f630f2911c05f00c22f0c0e481c317b22fac0d48f82a4430b9c16c8c450bba309a90fd20f187520fe41d84b9107d487602f8c42a437017c5d95117802e001c88b52198a522fda90bc06100be2f4290ac05f17f1484e1d1832308012ea60328ba908aa115c6ac4ba980ca017c5d58451175148462728d48a41f115422b8f08a41b019402f8f4f24171154635520988aa3c5a88cc4052231481e39c916aa40b0ebc1bf4f9f8c3216bc7cf520384ba1a440a85191a322060a900c06100be2f3c1b18c4ea3ff0eec7dd83db23fb1bb43bb516f875645ba8fdc53f0b1d1ede06580b90f6d47e633286fb08aa1104004806aa3ef0b6489551f585b23f72321c64304ad3ede0e481cb1f6d47ce303860b044947c610691ef85ce095a852c4bf214a1c5a8f6c4af089d47ae07c83ed04111c9e16e80db203113f627e86d68e1f11942dd87270e1d47a60e4810902a1479e16f825ca3cb06ac8a551e38ade01fc1098fdd04ae1cfc35a830b0dcb1b942dd5139a27218ba8f0c1770731477e3ae87330aa547762fd834aa3b70e148b951d983b246228ebc4730909219e4338348a3ab11b424151d38756027c16750e187760f7286fc087010a437a788c2ff0ba520ae7888c4508a63c6a3a5cc0d1d36114c74e47358e6a1d2a39cc82b0e7140ee3c38081010a0c6c11e82cc9fcb08f41ae47878f0e2086410882691033f9403548218a12440441047878f0e2202442c2af19b121c604380830a09203e40788630a3221c2407c5130a3a2212404c40b0c9d1ede2ed84ca8f0f202440787b7101240ec88087870a16218a3c3d0e10c2e021c040863307421e1c2428421085a1e6c1168f6ea077203c30b83a50102020c0dd812102863f2c3f748098a1a2024880903b0a121e3a81dd1010102020c1d281bb0242050c284903b0fcd438606280c3010e021431e90e10b5146ee0408083237534562d686389a1f17042f647bf9a2a343c0ce8c7e8f6f44043df87b6a3a31d7436690448f7f14243df51cf8aaa473639b86d0a3970e8c040808506460b3a8e4c081010606ea404d1010a1220222dfc4970b7e1c9c33f503ba07641128e3c3bf079d47163ae86cd207d4406043808322012206043808311021424880886c8af315e430651c387460204042831b059d345e0408083194f345c65351b98c2e470a68bd1b91a2e068465b4ca7994e378a8e0d1c106cd470e1b3862d2383196c3b351bd8a1646f28dfc4cb090546f62848796a3770e9410181b89a230094060815a8e7b1cf43ba4ca79a22069465351b98336067464045f98bea17e427751b78442088c30651b580b6083432051b3892e102c2b78444a363042437c51af80fe125439751ad85ca074c80c51ab81b603945c251a983be063a8d3c6190c7146960ec80d2a34703e48d0c1db01a5467e257844c85730bac15c919d84320a927b7c5591ede18aa8cdc5d3233319643b15197a2723d9288ad1150881465607d80ed191134d616c82dd1a69464e27c84688903103c24051919fe619c40464181839204240c05179807645e28c7d0590cdd4636836866ea31700c4046512181ae00c489081990119))) (q (q (ReplayFast.packedGroup 6 0x15467f90190d02198c357871d1a5e130c2e6859b0ad20a0c12b820d1a4534be2af905f1a4534ae10682549a4f018c0328d2d05b20a2469e4cff80ca01e403f8c8508f6358a434c5af0ae521862d783bb234d21762c8851108ee1384280885d10aa218428e888290bb1644288847709c21404259842110ba21a4317870508b1217628a851310b91df6693805f0b22032c05c806500c601842728ba71a9233fc6948d510996179c3be8d389a4f019402f84e5174e352422a8d4c8efb126402a81d109d61df4692c0e105b21cbc37c865f000a01a2690c56f23e1347e1098fdc99a347342ac487785be406a3f5c0e100ca018c73a8cd1006a1e161579180887b0b6410682af087906ce05c801b036510f6807808f087a19bc35782568e57185c8118fae8e1f392422a8e448bf3396c22a8e5e8b231cac2fc859110ee10fc42a45918b2213942c885f90f0a1c3c06580b900be1fac61c84510ff230fa3f5c16d0b211e16387805f02da310a387c0650e1e05b42728bfe8e1f139422a80cb017201942cb84cb02da2f822fcc7850b221c3c395887d019602e4032806300c205b40b4813d241e2f845ff8e9d1b6e391442a87eb0996179c30a8edf0c5217e43a24d0b87561eea3c2c59100ca017c685470f89ca16422fcc75d0d9a3eba2c8c72b0e1e019402f8bab0b22359443e877f08ae038c5d480631a5a0154216885510ea1854314875d0eb61ccc7d585f909de155c26884d3006a08348c1905e8b231cac38785910966032c05c84cb0b2e21dc43e86130c521d8c3ad87031f56116421084e7099a3f1442a470f8e1e489c6bb470f8f0a114c395870f019602e403184cb0f6e19cc6a98d290ade165c43b470f88aa3534636839305121c3c6a04d1d9fce1d3a68dc07900fe2dfc23d8bac9a27017c0318ba305b20a245d24bb18c5219343ad478580be489c5d8472b8196031c05c806500c6018402f80550d121cac3c28baf17562e9c5ce8bb1099605c45cf81c30a4613cc26b84e708ee11f45d68b7f00fe124c205921b08d203642f387b70e222e9469a86809a1b018402f8b9d0386032c05c84cb00c62e8c0328bab00aa179c3db8ba5176a34d4072849b0ade34342228011002a1be2686c6fb202a160c80c800d029d1e16395806500be1e14685c16d18753416032805f18bd1e16344872b019602e4031805f02da30fc60684cb18861edc622856f0b2e1e12382c7050ec933f603d8ffa983f1c243564bfd85ca41e23d0c50d0f411fe62cb84ca8e571cac0b68bfc8f0b04e4286879c8e572ff434480cb0172018c395878508a635cc6998d5f099611dc23e85cd1ade323403f8493081600c406b87f9183e35e23fcc0611a12018c69985e11a860b643fc81711a3d1fe602a81c31fe91e9e366834c8f0b1cac2c8c0651ad116362c886010b191cae5fe8689019602e403287a71aca132c3db8d6b0ff201946b285e71a7a038467e87850e561c0422c842109ce142426b88688f0b1e1403180651a5a0b9c0308d030a6a3fdc284849710d211cc6b14cfd806a018c0328d2d05ce01846818d6500aa18bc3b2872d0a6a070c286905f0cbe1984893866d1ac60234679c47919091fe603287f88f4f2ff434484530ce6357421687a718db0a0c69247a78d8a018c698803500c2341c16c870f07ae31b4679838d0f4d33ce31787650e5a14d40e1850d20a931b61eb80e1054e0c3483686c68e1f018c69882d901c208340308d07018e05c468e81c30e8a417c83c835f0cbe35547f7903104ae15bc6ba46c585123502339c0cb0172132c3db8c6d00c634ac6b0856f05ce126c2e686730e1e356a339c0631a56179c69d80e11ac20b9c2e680c9004611e48668c8300f21b141528d370556406c339874098db179c2e6847708fa4334679817118d91b1606380b900aa008415383ab0746063c10486c51a2631f46a28d0d00620b9c7fd46c580c2015407082d91fae0c44362866d0e8231d40e18c7099e7031c05c806300c201540108d2719fa34bc63c80e11a6a124c0188cf3054e0eac1d1900f031e08240e481c31bbd33ce0648023054a16a2636c06100aa31b46858d451a4235c464780e105b2070c03f8493195700c47fa4c6d80c2017c02a849b1862444c68d8d051a7e321c0e18079006231b2387c40b0e1d31b603486630e4d2ff634480cb017201940318bfd1a9a352469484cb08a617346a38d5108ee1edc6a58d531863124c2058c1f85ce15bc3874bfd82d201942728bfd17ff3c3c2298f1897fb017c032868917c21edc41580cb0172132c2f385cd018e2f9c2948f0c97cf0194031806100aa114c01b8e9d1b6e391476f82e701be070c034865f0cc2199c893866d0d923c4c189847903da02346724be19e2a2e1e2298f0a914747dc0088444836706cc050489fa19a17a414b468980ca017c00c86891876483c908868900ca006402f8c3b00c236dc0318e9d097612e406381210066040444f865f0cc2199c345866d1fc61b248858eff114633945c38175212247aa5c3c06100ca36dc080805f187600cc0318e9d0172006c76f82d921320c42451c05f00ca30ec01980c7004602343a08199034a0a9c7228fa523d63b2c1558ede913f017c0328c3b006601a2344c01900ca018434492271b9d1a2600c816d0196031c03286890a52359a3fcc2831a451a2625d80190ff2) (ReplayFast.packedGroup 6 0x43d242dc06500c2363c0808063216238aa164c16d036600cc032806300c20b2442d8c5b175a02bc0e181c51b4a37346d88bb32156197c3308fef1fc6049c009810504aa46e443e4bad836605b4019806500c601845d68eb51b9a3bd408090ae975b06cc0b680df00662ecc5d64c5b90b606cc06f816d006601940308d011766340c62d8db69a0734045d981b310b605b406f803318b6019403082891ba1340642d82c9036605b403080651b9a33d608080df20cd33be080908290b70b240b680c700ca00840cc819b10b6063c705485b80420664063816d0366115c0c7885a99bf037c01980551fe9216e0cd80df00ca018c030805510b637c46fe8d811c0e383c0e1847b1c120a2403f848b1bf642ac16c8fd498b7070c5d6471f8c2a13be38f84ee98932ecc3c94bc98192031c1e547eb818e00840d6818e85930324063806500c20b240e181c51b6e37043e782c90386018403280cb0172132c8668dd0859306cc0b680cb0172132c16487eb1792019486685e9006633d477c8c21973a304e82890aa9793032c05c84cb08f2019431990cd0bd2177c7a882e701be019402a8f491df2449c86447eb819602e4265806500c6433475c42c9819602e426581b302da019403182c91792179c6098e9d1d2e0a0c3f54c138bce173406f80330192031c032806100aa01a432f86610cce1a2c33686c9173a326c66f87510ed60b64189835f20e633ba5e4c2c9036605b406f803300ca33d45d7d18d17390b2606580b9099606cc0b680df0066019406480610036008c23e8479179201a432f86610cca199c7f186a50d9207bc60982c901420ea4152824d0b322ebc6e28101024d2ebe019806500c6018402a8eb91ba23d2476b8101175d304e06f8065019201540118c13063e17842f382a5184231247a891271e91312617382df1db1304e2e680df00660194031805f00aa0a4c2ed8c1318923acc75d82dd224d312606f80c90172006c01182d906220a9c05081ad054a3122609c0651de601fc6094c4987ae037c03283d905b20c4462490211bd5312616c80c9018e019415490f5217a3b52610c06500c601846d28eb31d2239d475d807f05c6125c7fb4c1380ca018c0308e971b623ba473e810122f646d25f8c18f10b52f2605c8199003602840cd80df0066031c032806300c2015401082c30592063c7048deb1bea381c6f88d81080e417c0808ba70cc12ece2988688975f101c5d34b9d834a2e725d5c0b900360b040504ba780fa084c3224b9f80722e7606c808c9147049c40ac6870d351fd606380210352063a3d5c1a521b119ce01c859181b222620d9c05f00ca30ec06580b9036612cc2658d0508ba1c0c3b190cd0c5e0e2c031806500be304c0308bc90192031c40a83630f56312221ec60709cd06ce02f806518b630ec0b88bf10fea14c4031806500be304c0308bc918760324063838b07260f4c4058363189105b6032805f0b2219cc45181b3087a05b45d5443d887a017c0b68bb2887b018402f817102da2e745cf84eb1a1906ce06580b91146132c339843d0b220194031806100be01545d38c3b181a2f0c61c84991886074427584050f6e179c910882b184e15bc22286ff175e2e3c23c90cd187a06cc8f182c31841228e339843d00ca017c4518c3b1872114461f48a3887a19cc0b688a299ff019402f8bef17ea11445f84cf380ca017c62f8c5908a231a2636c451182d2f9e6158451185d2f861448be8975f01e416c80db0d012ea6030805f178e11445e648a380be2ea45d7467380ca018c33988a31d3a05b469648a38ce6228c5f0806502e205b468c4be18ce601946a481691c89228e0658be10172132c2e688a3006e19cc21e859100ca01540f480df038e31b45ff87b70bce01a478d8be70cbe1274173877f0e5d31b60e380df00ca01540b68d691a4e1edc6b5849d00d2197c8d7872f1ac601e46794be19146115c33980651e2a05b46b24bb586c61d125d6d0d500d12e8632f80689147019421e86731e1205b46ac477d8ec618ba339c45508a6164424c843d019602e4032806300be01543be81d109d619cc5f08bff1d36132c3db85e710563b742b780e111463492339c43d08a611540b6867290bb0a2477646739aba19cc6af477d80c236d40b68d00887b139421e472780c2017c0e381d117711b16031805f182e039c5f2443d9742017c42e877d08421644030843d09d62e7468386731a1110f65d0859110ba12643be842100c601843938bad0ce6341c69881d1087a322423d8d6d0512350403f80551a4910f621086730d8a035c01880631a62015421e8c6c975b1c9c24c80cb0172018c03080551ae634cc6848477099607446b7807f08162e948d98d790bc234946a14ba58dee2e8e38484648e4f017c24c8061175e2e7468d847708fa07445d68b7f1766032c05c84cb00be018c5d180550f6e179c5da8ba5236640543934ba1885a2e82329c65309852e8642e84550efa017c5d98d130b2201845ce84eb03a2018c5d1849919fe340c2e684bd0b3615a4141912b1742111410680111fb9340e02f8bb31a2601845ce81d100aa05c45cf80e709861c4c8d7872f175a01e423d8b7e99ff1df442e805f08aa16442988171173d21763be859100ca21742728d6519fe14c40b88d1899ff019402f8bab1ad2349c0308d0303a2123c07180631a5a)) (q (ReplayFast.packedGroup 6 0xfb40d9845302da00cc06580b900aa0fcc3bc84cb0b9a105423e8479024a179c2f08f4118623d1a092c0cb017211e423e84cb038605b408081b300aa3bbc77587b7219a01fc249840b1de21fac1738df91ffa415c397819b06c60d84322820d0249105606f8033082a032c05c84cb00aa1de408080c70b761d3c21b843b04a214a467d85e719c10fce1f681b308a605b400c81c301be00cc03183f30d0a11dc2fc8cd51d7e06945ce8493081619ac33886ef0d4a1af423445f9819602e423b84cb0386037c019810100c61edc2f3885d101617e4665480b80c620ac06f80331016337a42ec49b09263b02415c07900fe334a405c06305ba226466b4685819602e4265806300aa3abc66787b70bce01e45ce8eb11d2a19ac24d82dd0e5d0fce06580b90996070c06f80330202018c02a847d08f23abc75587b70512433403f84931d623a543f582dd1bde415c0cd868487db06cc0b68033003205c41f680df07e6202c034845508a6018c75681010196031c32f868b0dde16ec3a78ec3086e10ec23d85231d7a13cc234480b81be114c22a803300aa1de4405882b00d2217441580550ef2115401981010cbe1a2c3a7843708f60a2477d8e7f00fe46d2415c0df08aa114c019810100aa3d147468069041a197c330868b08f61d3c7a9843700fe1912405c0550ef21154141827b1df91de60e180df020242ac16c865f0cc61a2c7f7874f087e10ec89443f388aa1de41f9828319f11de608083f301be115406580c7198e417c32f868b0b7614a467b43f381be00cc1f945f9834a41721f9c069034a33ba163c079058d0fb6229845500660404032806300aa17e47168e6d07da32fc03c80d70506387c163c20d058e417c21b918287db0fb41418e1e87db018c716803300aa083423d82891cd638f403f840b230642aa163c20d00f2035c82f865f0d163fbc8da814f087202bc12b412988f22e4200cc1b302da018402f8129178604041638c3f08a2123490e8c3900320744275880b184e0fcc02f812902da01845e18101058e30fc0d9848d08a230e400c81d109d6202c613882b0d1a3f8c3bc805f00c22f0c0808063181a031c05c8127033208241f68375186e0d8c403480b80be01845e18063181a0b6407492250df10066094805f03660b1c61f806300c2006443e888b10160dd41d78706911721f402f80611786018c60683630e0d20ae094805f03660b1c61f816d00c22f0c0808063181a442c2dd801910fa1c1e7e8888287e700fc13f8c02858f04a41f987070d2a1bfc0d9805f1872101462180611786018c60680cb018e01943db882b093615bc16384448e0f06cc02f806507e604a462187790f6e20ac24d80cb0172132c2f38c2700c630349108061178605b4080910b186e30e402080c700aa1c1c5c7807901b643341f2922304121cbc0cc90e48e0f032c86781b107ca3e0a1f9c16d00be01840948bc300c630340d980cb0172015423e8b8f08ee30f4249840b099609445f58ba30d1a0fcc0e48bd90fea227a1f9c12900be05b40308bc30366040406580c7029e0b1e27585291881094601c80790202070c5ce80d90cde19ac34786490e5e09440a641298366019422a812901ae0b1c5ff8f2708fa33b2163c12901c2035c0d9845508a60b1c7718edd08fa3372163c0cb01720b1c2f384ca858f04a406f80d70366115405c8065003633a438783f30bca18cc163872087e701940d984550252035c67480df0e1e032405c83f30656027c7c1412982da00cc03481b308aa019432f86ef02522ffc79384771e420c4e24982c988161192094c661062604a4164816d036611543368033018e008423d8ce9011a06640d0818f1c010b260b681b308aa01846dc810100c63a843308fe30cbe00cc02a8f1d00fe102c8da8ba71d063b3c09381991756120a094c3130ef2197c38381b3019602e403180610252368426587b70b9a179c6df82c91b5904a63308fe3019602e426585e7219a05b4080803300c6017c00d8023085a049c094819906863e0c1d1824d051d1de602f816d024201840ba45bb83a213ac0a743138366114c0318e9b08aa3c2c32f8707019602e4032805f09961edc2e685e710563b74164c49b0ade0b742dd41b382da032c06380b900ca018c0d980330592316c74e8779241e2ffc78a84cb0f6e17342f38f1b1dbe0b7407090ab0cc2199c33686c906260f5c1048199219a02340d88ce48ef3019462d8f190366316c032816d00660b240308db71a063c54071810100c63a7402f80550046489c78b81d1091e1de44458edf05b242ac32f872f00fa01e47658ce5051e0b047d2488b98b606cc0b6806100ca36dc08080330592340c78a80e3244e3c5c0e8848f0ef2031c05c83ed111608223bcc06100ca36dc0318e9d00aa0dd477f82e506c61de47fe4d05a08e18ba681c0650196031c05c847d09961edc67285cd0bce3c6c06b80691dbe0b7433086670cda1b2418983d72241340627a818281170abc0454c5b82e20b225f8c30907bd216e79f84571e990b2603282c91c8a216c71d8065051239a25d6c1cf17f9216e0b68065059206cc063802110b606645f8816d03660b240328e4510b606640308d8f0202018c71590ab0cbe1a2c8858e510cce1b2416c80e10172006c05082a7061a0f5c734806300ca38ac5d682831c392eb606480c7217a) (ReplayFast.packedGroup 6 0x5c402f80b3058e09446308bf507c203941f643e18202017c1f083ed985e0a2463443e18386102c249807f0196031c02f805505b21de41f684eb0e120f84633425182e202cc16381010196031c02f805508fa2e4c5c2807f0926102c12881c3171a039416c877907da13ac3848b9707c30f2c23442c780c6017c60b847d171102ce080806300be00e4059859117c902ce04480cb018e02e402f805501662fd45f984cb09260fcc1638be923560f840e8921887e70b641738be90bc22fea1f0c055016600e404480790202017c0108ffd07da0d8c3368bed011a06648d4922c816700e403c8101038603640598b9c879713cc291425180be11f41e54129816211dc092801902e205b408081b300c6017c02a847b02520f841f985f9182e2fd40e181a501b22e7c059c66f0cda1a3c1f6814f016610dc12845f982da00e4092801902e20374144921503862ecc3d543f3824a006402f83ca87c3017c03c83cb85122e62094c0b108f611dc092801902e2017c0948079172a2e145d9877e825302c423d8477024a00640b881b302da017c0948bf517d22e14246921501d20f2c0e881c917ee2f5427f87c0879700e402f806317ca0b6402a900f055e1e0a094c0b108f611dc092801902e205b408081b3018e018c02f80550042070c0948b9517122e3424680e717660b643bc841509d607c45cb8199245a0d8627f81908253070c092816d020206cc031805f00aa00e40d280d9173e1eac3368bb307da305c16c8c2e8163049400c817102da04040d9806300be01541b083cb07e61af40588685038611e40948c1118562e4416c80e5034a2e7c33683ec825311e40e1810100be01542028041025202cc054849b07da19b45ce8b990f6e2e6a094c47903860404031805f00aa17e45c48b8d17320b6407281291ffa0f841af8bc88bf3070c031805f00aa069406c82510bf2306c60582dd0f6e3072342c0b100be2fe409483e10192031c1e84129819602e434240b18202017c02a8129080a1e0405980b10152126c20a87850f9e1dec5fc87b717f51f3e02f8c330f6e30d23c2c05f18a21edc629477b818e017c01083d903de06640d2819b031e11e45c141298202018c02f805518222fbc6158c4705b2070c07283d9082a07bc0d281288d7b06cc09283cb07e60d8400c817102da0404031805f00aa1af43bd849308161e046088bef1856311c16c81c301ca48ba3c0c10100c6017c02a80410f022f945fc8bed22161a34322820d0f070a0c5f1478180820404031805f00aa1e046148c0b1866442c3468645041a0a0c60047818082040409080cb018e018c02f8781181e0b6c3bc84eb0f0630623c0c0e50386040402f805505b240647fe864906c60834628828318091dee031805f00aa2fcc60a8c2d1896070c07282d906c6318c7fe849b0f6e319235ec1b3024a0f2c1f98361003205c40b681010192018c02f805500461af45f98c1518aa30b40e184050082039416c83ed0cda19145d3820d184a301c15282a70582446c5c946bd8032032406387cf0d791de60e180e50df11af60d98019024a0f2c1f9836102e205b408080cb0172017c265877903861dec35e80e5219a30ca3bdd0cd00c6017c61982d918351de602f90cd17f11af606580b90996102c24980c700be015437c83ed09d61c2423484f30a46433463543f38d7a0fcc03f80cb0172017c23c86330996178c63146bd87e601e406580b900be2e64342d0cd09950fce03d807900fa0324063805f0042008c1f98b8317160a941d5818e87e701ec03f805f0fd611e45ee43ed8d1a0fcc82b43cb836604941f6805f06c22f9c16c801902e233fc07281c302da040402a83cb0d0a2ecc0fb841507261dea342c3ed05b205c467f80e503860404063805f00421a14885868f0d4607bc0cc819b031e2f7a342c05f02e233fc62683930386040402a877b082a1a140f743cb80be04941b081b317ce00640b88cff07b20f5c1f682d901ca070c0b680c700420f2c2288bb3188e1af40f881990336063c5ed46bd8386040402f80550d461054347807d00f61d446118bdb06be45c21e5c17119fe0f6402f83cb18991a1602f80210332066c8d48bde87970f5c06480c707160f2a2fcc10121811056351869f0d1e1cbc1f9c43b029d0d860928019036605b41b0828919e50fb6031805f18da30421b0c05f05120d842f08c6f00c601942c6805f0202018c02a827b18363164604856f080a010410687810ca247c21b0c0cb0172132a163c05f05122fe2092c01902e206cc0b6845307da0494163847d1cc20d841448e3886c3018c23e8e29019602e402a80e121560b6432f84cb0f6e11e48668e631cba1fac89381c91bc90b1e092816d006600640b88063058e38bc657828301ae384c14487851c450b1e09281b302da00cc00c810106c205c402a82891982035c163827b1c410d8609283ed003205c40d9816d06c20fcc06b80e119650fce23b8171019602e420a83f30b9a132a20ac033020201546598e3f058e0a0c70a43f38066040485582d90cbe199c364831107e6330465e828300fe102c8da8cac87e70a9c08090ab0cbe1a2c88586610cda00cc02a802100460b1c04682ab033206841f982831cae3e9471a43f39c3246a46ee4361824a06cc229816d006600640b8810100aa398465c80d7058e0a0c70d412581be)))) (q (q (q (ReplayFast.packedGroup 6 0x184430c8b7097bb0cbc8214bdb85fa17c25c5c3a317152f660bd890a97af04c40174bd59f8e18ba5e9c31f0bdd0f4e06783d2964314645904bd1885e45023afc6110ebd2f3e1c38374979b0ec48cb484f8032213a419c01910652f2e0f68bc98776465a5e3c2f5178b077c1e84bc182ee44c25dfd04d0c752ef618f82d2977718741dd8638977307ec0694bb79f621a0a5d9c3b51f7e3eb43414bafa07241125d5cfb30c712ea62d783ce974f077408a8190973f410c3174b9d897217425cdc6190b5e18da5cccd0507bd2e5e2848a02972b14547e84b938dd60f7a33bc0e90ced2e468988fb1207d2e361da8ab497170c6c1694b898b2a158a5c2c431049615925c1c5af234d2e061918216913f16642b1489d8b5e049244dc3b520511f7e00c87de913309042b1488b8972175a441c1d5041121f618e82d290f716bc8e348758c22185c4e3486981c6429242ec61d1fa5216e0e58fec90ab1864434483b81c647e2415c05b23591d5e0e8875690171244806465581c61952276c4b309d910e604084388fd700ec81247cf81ba02323e0c1db0a5113ee26784fa8f770374875476d81ce1db23b5c0e50ed51da624987688eb30b8c3ac475580621d520d9c48b03651ede0f080b88f5707841b0479d87522272045c0ef01151e4e01c8b9c8f0b18f490947838742226a3c0c3bb1f751d4602c87508e83035c3a044bb83c212ea09bc13723b51dfe1798f728ef71c9c414476f8ade17e2393c07b00fa44c2390c4b105ee034a383c4ad22451b1611682b48d7b03b439046898bae466431746858c160dea323c1e90a69190e7f3806a8bf3445c32145df8426479a2c8c61f0c2a186c5bd44fd8c4a112a276c45510b512ee08e84fc8873017c0758f8a882b0834172825487e7135c28143ed83c2452a1f5c54b005d0496308812484a3103c7bc42178c7a17c20d9c40708d105b62bf91ec817312a42b840b38a9a11c42d240b1842e0992045c2bd00ab012c05040238c2614e48ef862a803715bc8f7401980c2017c05880190366006c011805502e22ee202ac061019602e402a845500c205c46c94055899605c48668d948047006c03080b1003206cc0b6812100c607a4011803308aa01540de808b1b4e375c64e8289173a304c6d9408b80c2032c05c806500c6132c31990cd0bbe327c6d48ddb0b1a06942b7879c80ab114c03080cb01720154265847d219a372202ac0df08aa018406580c700c601541288da71bae11ec1448dd31b6601fc249840b05b242ac32f86ef0e5e11a40e384f30a4e3752011c16d0162018402f808b170206940f4801b0242032c05c81bd18922f34265805f00c2008a045c05f0162018400d816d01162f345d980b3034e1e4a059c05f016201840318bbd003206cc00d808b179a485c1448bc105b22ecc43e877f01ce123406580c9013e18cc3dd80b310f6173c1848bd310760fac1418bc50b962eec0e285690dc902ce3bf80e703d201542e6865311061c9c0e28fd08117017c03080cb0172132c011d0cd17a1006e0588019036605b406580c700c6018402f817100361084229804117522ef45dc8bd105121edc5e08bd301ca0b6424d80230fd611e45db8bcb0206066c0e0864709f213cc2938bce8047017c0308063177a0a245e082d9177203940118055170212140d28ffb01662edc39387c109fe2f3a00dc01902e2018402f80b1036605b40458bb9178e006c5e6847d08ee2e045e580390926102c5ce82c38cd60afe37784648037017c058806100c62ef400c81b302da123490b8bb301ce0a0c5dd803f041a0a245e082d9057e2e043f5801b176e0eac0cd8792857f2ecc0b681a5055e342c624408b82e201840198455057e375c1418d9f1b26037c82f865f0cc219b41618fef00c2018c6d3820d05b2095c21c808b193a1fac6c2807b020646d2045c1a501150afe0198061019602e403184cb02e2173415f847d07da36246ca8c9105120a0c06b8d8b1b0e0abc16c900920490fb6030847d0066037c1f68baf193d0fb623e828905061edc1f680df0066018c03080690cbe19847f7866d173a32546908ca087db00cc0318061192636646108d9a857f018406480631b46372414487b71b5e372c16c90ab0ade197c7f7901b23e236ac15f8d9c8167017c0308063177a01541448bc105b2415c336808b05062eea00dc0230172018402f805500361fac0508bb708f606c40818bcb1772102c0e0864e80470324030805f004601f403c8bbf01662e02161c2891b6509460308ba908a611546e3412988a2319a092c76f0c6d02ce16182a4816306cc0b68019024a02c409480b3091a12cc0b8806300be09443628be5182a306c5d9807f07da0a2460543ed80be018c0b88be50386040401083ed029e1be434782db0d46303c0f88199033646a45eb43ed80be018c06580c709d614a460c43e1834e07c2163c6570c5d09460d9816d003204940588129016612340b8810100be09445f9921500fe0b1c34484bb03a213ac37c82d917c10b1e00c8171024a06cc02f80cb018e2154275921884a305b40d98019024a02c409480b31766215421f84eb09da06cc0b68019024a02c409480b3176621f431487670dda1dfc07381c3091a12cc210810100aa3e8c43a82c704a21b947b742c790fa0b94383425181ce070c24684151ffa07dc1b183da8167) (ReplayFast.packedGroup 6 0x38ac6158393106500664258f670eb63da400c80cb018e14a40318e1d10a5018e425801910a63d9c3ad8f690032018c0309041075e0dd44014e1d80c6146470e9040908f00644234e1d9c3a3a8a717d1fd1b0913c619a91e089a7040426984f09bdf126c1068dee9c5700644294e298032200a711c6db1c3d3886101813902e9387e19883989c3b01841b18dba9c37037c0f7902f00d538660bb90369c2b114c7a2484b8032212a709c5d3233218aa707c6090c020dea706c3310c99382e36683310bfa1932704c03510d1381e19a83b106c937ee31e83230bd910f621e85648ca3083432884149bf3027c2424d35874234d221cc1e708711fae06d87ea8b7f01fc2df4df580b23ff26f8c1c11f6d0f160e283c48c9701ec3254def8ade404400d483b838636523a7c457006e01aa002c83b08aa160c3a78015000a44523e3c07b0f8d2e4e5c9904486ab0e9c1aa4ddd8b5a17423efc2270ab1159e28a8fba8ac7169c3bf85928193166406483a9048a158c3049136886710b487340c98866166460b8dd3085a37442b38561044e181c304860109ce04c46f5802f00c2031c06483d11bba1f7a6f5c081010e12126f3c6310be537761bc826906fd376e2848b0e9baf05541bd4dd58c06181408f4dd38c7a3dd26e8c5431ff133ce0b781bc886710cc6794dcd978a0dd26e5c6090c020de26e4c25f0449371e0b8816f0529371634c86608c33184430c4dc183ce0f423efc7df109e00645ee88029b7f135c26d86d69b7304e48e44db783aa1b5a6b1cc251ac62d2a53aca7515dd36d626391d49a830eec4dc412b8256427a2c8c5911a8136ce19c917c97570ed45d5903e9b6317146cd85f09b5f3a1c67682ad1da536b621f8b429b5712cc7ab4da985520f6a6d3c5c10b4d369615486828b1b1dfc2c64da38c6206f2442cec7110a39da6ccc0871b31253e1dd83b5129d367e1da83989b3b128c294458d9f1e16326a1c18b1a85366e17582f10b4d1f3e01e87ce9b3310440174d958202053a6c5c32305a51b3e36783468c33164430c4cd599aa141a0c3c187036e075c08f4d898c3a456a6c3c4eb0f8d29d655d83b114e936161da83dc8e1f1c3c5f54d818c2247047df4d658c4a35ac3064d4d9a9a35926bcc3b5145135d65578519153935ce019806a82330dec08c860c9ae316ac2e282a49adf04bc0174d6d86760cf40174d6b867e35aa4cac9a9133e144c4ca4d6b868200ba692c05b1a49359654183bf1479358e28c8b269ac30b9c07190f49abf1484294818903f606da6aec4cf0a3a3f126adc5110249356604f84829aab182c1bb4d53876a0e5a6a6c3bb076a28c2089c1890a0d044608881130c19352e0b881bc977308045dc4d49837205a40dd4bb7a07e0ed45db4d4786620cbc5164d45a38a3efa6a1c4df0a0535063098b3c99bf18ac7df8cde9a7f0eec1e74cd199a20d1a69ed177036d30d61168c348ca7173c32946198c322cea69dc9b1045a287a69cc40f0895051e30d81469a6f29c43144d35871a4522392cb9f0bf61c92699c3bb07b5152682484c287d715241f54d3189b234b20a3cfab1ed2133c28e84f10c76051c9024bff8e3a1a9a392c7250aa91dd631e8bfe8ebf41043af87749a5f0c247b0853307bd34b621484e69a4f08d4121802e97633dc41138f9a8efb412425f47258e6e1df228fc617176102d605a87250a3d348e04d81bc9a4305dc0db4b258a2a14645924d1b8a122d7268cc515214d344e3c08fb317cd343628489429a1702fc294479d87221e72684c38f0f39341e28c8b9a9a0b186457a4d038612174a3a3c17122691ca6394874699ff071c60a4cf9824206da67bcc5b23323f3a149c7630e7615d2022c045052533ce2cc82470acd33be30e863899c30cbc30b836499bf184c5104cd78ade47d266ac4a90a51334e0408087016e03148df4ccf8992120a538c6110c2e184c5384ccb8a8a08dc2b24cc78a122812659c13909cd32b664e8a090a2627f264ec5190a2a27ca649c1d9036d31be25c8f6098db03c42654c6b86120f6a633c41f005d31960f483f6981704e46054c4d8c4a098c29f85950b1517f626685fd18992fbe3128bee98c7147441f4c61a3363efa62dc5af0ba1163e2c7858b18ab12bc2234c538a320492626cfc109cd312e91a8772989310fc42a4c47845a184461a4bd597aa0d3261acfbf1ee21d742fd92348e7308b47b7922b0bee1ce2619cf431e96114c6334c319f7218ea617cecf1c6614c47684b218a2a2c82616c50d119d30ae1dd9040985314344c0454b8c4a152c3064c2796a614245b24c258a3a14545984c2392462d2c285892c924714242868922972f2e5c5064c21813610bc2434c1d940214245054c1b9836231428589fe9837142428688c297a7165c5e948f991f2142447d4b2b8a3a2caa60cc42109cd305e2a282370ac52336508850d1199305607286e4982707b48704c1189ae014402684e68caf195c3154bf585fe2fd2605c20303792ec61978bb0981303b40504573887e15cc3164c078e521d6a2b9c7630e7615ca602c5390c263dc2601c32f0c421932600c5670ac610c48a64bff864e0fe25fdc5990be52fe6312837a97ef08b45eecbdd1ec9085e193821697eb07a41ef4bf38652424a5f7c26321192fa61168be7865e0d1a5f2c49d1fad2f8e30a8ad497c3127c25585f097bf)) (q (ReplayFast.packedGroup 6 0x3f1c01a8fd29fab056c638405f8932017c6454fd381c601aa7e3c45502de2dfa7e2c2a906210dae1b58c7e9f833e3c6424d1f80fa347a7dccc7b22e231ca7dbc1bf038e3ece6ce8c8a9743096c7ff8fef00062e827cdcfad1f353ec60b98c7e9f5b03a417384550edd017e249848d190e3224043805e9f4711dc6414f9b96fe0a061408c7e9103000c00788809f1715fc6464f879f0e32040e587b718e53e1e0df83e507a1387663e82dd01d211543b78c791c3a3e0e1348c7e9c3b31f422a848d01d231dc01a806b0cd21c7470e4f7384ee31fa7a9c16718fd3d461468c7e9e9715bc202849b088915f68a98e1e8af315f42bc40938756024c0de4e5b865217cc07b82988f7f396c3df4b8d971a2b9a6a6ca6d15d20ec455b495192a228ec1df8a7e92a30eec1da8a2e929f253c4a8895d077e25ea4a7c94f12b60ec44b540b181620a6253acd4d14e93d267b28a6c9e8f28e41df8a7c9e8b14e42bb4f4381be07ba7a0c0e5220d3cfe24e872e829f07242c18ff30d4a053c87b81828b1717042c54015802a1102786c9c112ae08b45304f0b876a0eec5164f098a4e44040694d79877635e2682c61b1a093bf6347875098b311542288c589df716842414ef99146060a1c2c38522ad3bde7b28fad1ebd06e6040808303713bd611386e29de70ea40a191c88f372194285879a997332e43c04ef18102021431882d09ddf020404282ce9ddb133c601480989262022775c0c301820f42774c087010a16aa771c19d03e13b7e1d1912e9dbb098c18f859707160a4221ec42d087930d601584dd1203141c61a850091ff24044818b8311fd3b5e76b8a9f1db314344744ed78a1614244754b4d924a14345a648f991f214342858ad69dab080c09c916e9da7021404390d69d9f151411d91549d8709048aa43338666048c1a44ec1876a200c6c24ebf857a010a75ed0510e813aee127828e9d73058c1bc4eb78e6648d42fd85569d6b13fc7c34215841a08541a34eb38bf60d1a758d08f10a53abe0d7892e9d5b198433687929d57038c3a74e978a8e169a74acea51b7a0d8c78343ed8a0e0fb42804e91845a1c92746c5950a7e3daa745c4b109520ffa0fac53103e9398e1ec82db201538ee71d905e9cbb0efc19a83969b4f151c6d34e5b9cc6396c72e4e7f8922387273ec6ad0cda1faa73bc38321e539d62e083fe9cc7069472e4d558c0635523b7c49b0edd398606b806a9bcb12842264cb9a3fa4382654cca90342066c65c4ca9995206946f24e5d996a066c6524e5b834237820dcc3a5037138fe8db82a48d4f1a9c38e84be9c7b46dc7d24e3ba0c60c326bfc1c51afd38ce2058493088534d619a83989a030cb41cc4949929241144b34c3583c2063a483c1c32096053200bc9111212145448340118022005c7ee436980b2016c1b444d18d1e19242688d94971304f41ae492b8916130246cc051049920fe0a191728e7b1cf431d47358ba21cd42a947978ac211dc6b8458b8a8e162a3cac29b0d051e460ff83c907ed0d561d08e32835f06bc47543038c7a0c9c2cc85ec835f06bc493892d1c761d743668303079e0d5472f879112550d5611382451cb50c0e0d7892711f638ec3ae86cd077e236418188c5207e089c72f892b06aa1e462d789290dc715045c4435591f606bc4938e3b0eba1b341df88d90606231481f82271cbe24ac198892d175e0f041e1875b1ed21d8c32c87950f2220fc1aa85d11c5631821aac6db0ba23184247830b0552415c1ce869902063402181c3a1048a38ca0d7c8fb125a184471d875b1ed21d8c32c875d0e661e543c886e312560d544588c35118a0e341d087970ba220fc31c85d3091e074c1d782ff06060c2c1fb90570cda23ac8e388d91c6638d411381af0aaa45ac7b7853d12523f743e7826319992ec623a85008f2f24b430886e3125622c461a88c50f2e0e3471d875d0db616b42d789290a8e169c475829b0efe0e5c1d783bf11b20ce431283768f2f17ec1968bb086ab23ec371892b125a184471d875b0daa3da43ae86db0d9a1e5c42582a707460c6c69a8b8b05960a6c15188eb1c7a0f3c5c186830b5a24a4462854707fe0e341aa90f306ba0cb4302833d11b2011c1b2802f049e105c2c94e3d91f61e543c883af077e0f041e188d9070e0fdc71e85af1252098c147816106e938f63ad8f690ec619642e8883f1c56174a69ac227047a3972371ce3b0eba1b3473088b10dc6231469a82271c7934d671d875d125a398445886e3118a0e8c19386db10962e2c1658097053634d41c388d91c7e1a0c4754d35874618f43c283f9075e47641e784c70b5a2e02371c3a3064e18f41c6823d1a6a1b8c1fc90f303b20bd41ea4e61925a18f43088c3522b2231272fc599226539764758e5ba07e231271fc3bf11d538f681f88ea9c773efc4964e398712080c1fb4e3587023f0a719c38121e538ae074848f1fb10ff61d183230c7a0ff2714c0511b31357e31881391abd388e0ea808301f6400a710c1d5031d387607490809857015c837489994821424521405f81ee017c0f3909a90a7124c205844087e3040c0e0818284470a9411185a487cb0fc41f28632909f074486248478a822262419c5410b4d200e71186e88197018402f8e20818f18547e54063824245a200cc847109e0064031838b1c51018e42788470032212c7b3875b1ed2) (ReplayFast.packedGroup 6 0x123463f8d871bea322c1af8363204232020c2c27b191e3d4c63881c900f61614642805904de122425584b1094a1a046438c8b19121bfc20584eb120e110202fcf5318e23dcc63c805f06c632041af8c7d030a424a02fcc7d030a3dcc63c8585190a3d4c6388021004a00141ca8c8107961224246805f01a646545bf874518e90f2e63e906f20950e560c2906f1ee631e48258585190a3d4c6388021004a0014244848d01a6322407b919516fe2ed463a4185a0de09ec6478f7318f23d4c63881c90b0a321413780ff000a0bf417b8c8118f60d8c1ca869b2096061424c84f32066322a13dcf7318f23d4c63881c90b0a3214137856f093609ec1e58c7d20de423c1b1909119010f2e13d80d10b0a32147b98c791ea631c40e480ff000a0bac1778c7b1902084c1ca83631e7e1d6464586ad0d320f2c0c2427b8b0a32147b98c790ade3d4c6388005210609ec837875718fa0a061b1900f190109ee2c28c8509363dcc63c8f5318e2072403d805904de19fc7f0827b18fa0a0400d905d16fd09ee7a98c711ee631e463f8585190a126c0e4826f00f6016433f8fe10ade09ec8f88c76a11f1614642849b1ea631c40e4826f00f63dcc63c856f1ffd420e2c28c8509363dcc63c856f1ea631c40e4807b04de0d7c7ff87578b0a32147a98c7101fe0084012800501aa12040698c890946127c6458757190d412e7a98c7100f6072407f826f1be91616841904b18f21614646504b9ea631c4015904b03a2434c645504b84de423c84185691ea631c4825836319024244825835f212700141ea509185de0bd463e8c7b20de347a847c02b0912111a842cf5318e200840128005213a03f4640908506c631e2841c02b0895412e015844b209612b46458f5318e212240e884a11912120413784a7190e01fc02c867f1fc215a4646858504b631e283cc06b000e0952348c6910bbd1a6e34d86af042641961b18254850341bc2b786e5050141760038ff4a09700ac2235025990e15a442c501b9f8e1dbc5bf50018042009400280d50902034c2528c888b13058c63a45878a52322a1b5c0050a510c862c385890c1909be16a9001191e00a4190826f20360992137c32104de31f416d836aa0034174190490788aa419a190cc7905b231f4002802505aa241c1728c810042034c16f8c7b00523e941909146920f008463c900119120b7c63d82d918fa0b9464082e7191e029c16a80ff000a12c464583d5217e0f441af834118ea0f5c1f3859f0a6204641b9890718e140061738c8f000a12948004f7d838e3df2811c03710d13cfe17384eb0ade408a321c49105d240620f1c49b0ade110a036cfe10bbd0016833806d1e7e32240028c85019e115c0ebd123190501b679f8c8900da122c64380051f8101b68338f3f191212047b98c7900da01ec001800d18e607740ef8c711902190c885406da04a31d479f8c890902075c7b98c79037e41e40368c8b05ca32040f181df18e231cc8c380710cca067c0a750259e7e322424081d71ee631e40df8fb103aa07645bf8c73190201ec172806c8903038c83341d78ad200146428f3f019e113c42c8480800b3cfc644800518e2075c63a80e7091a0774639807b037e3dcc63c805b03c63204172872f0e2607946458531204a41945bf5025800a0594638476188a24372002cf3f191212347b98c79037e1d8463a80e7000a13ac64581e703c23204639918705ca0d8c03d8df4800b3cfc644876118ea1234073800520cd1d8679f8c89091a3dcc63c8fb103aa076c0ec8b7f18e6322c64080e309d61d827a8c5690b953cfe79f8c8c882f126420b8c849e7f3cfc7a88b7e9e7f3dcc63c805b037e323479f8c8103b2077c0f38c7518e6322c06f807b204a321420b8c7f0512094463e8c8305b200dc7fa4417893a12546478417190d409679f8c8103be31cc03d81d918ea037c0f38c8b03c631c48c38c8d1ee631e40df849909d616ec692858318fa199482f90909e7f323479f9024882f105c0b64f3fa09631c40eb8c7501be0774639807b03ca322c64680cf0176132c7b98c7905ca016c0df85cd0bb61dac6478f3f0d85412e7b98c7906c60b94646908f209631d406f8bb521ea420a848c27f18ed423e3498fe11ee631e41b18c8d037e2ff420a80e1210731dc13f8c7ca103178426550799ee631e40df81e503ce31c45fe8c80a0e71684643506f81c2419e7d88b7ea097075c0ea904b18e10dae1b58c80a0c7126c24b8c851f1e321a13ac27516fd3dce7b98c8ca0bb0b74814504b9fe231ca137c26f18fd4126818905aa087038c615503983c6056a818c035201940be0a681c302e231d2815c48b080e1192814cc8d04e631f213ac27518fd409663e825d851231fa009c1cf00b20d8c812901920561abc009825ca04b003400792029f33173c07482d505f20bd463c8c7b1f3631dc43b8f991f89408e12e869123d119de2e78676a0430f9c8614e3b85ae0aa48398e3a9fab13ac7ea501b8b0232327bec48f1ef940460f385a12195403e8748c7ea01b31fc1348c7685030a0463b4f4ba3663d2c7d18c86a01706640c75009838a0b6c397500380fa0b8480c500185b20b7c63e900118f53ff625285289ff7105c7bc4ff9882645fa7f9cfc718fa03a401a806b0cbe1bd470e8c8f096212ac6458c8710a613ac7f6c16318e13f9e079919516fe))) (q (q (ReplayFast.packedGroup 6 0x17c7b98c7905b23ec45bf906f00ae41747ee427b9902128400281d30b0d06160308fc082a3418c6478061190a3e2c8cf406184f6018464481511f6e31d40b18c7103a2322c25187c082a33dcc63c80611912054402f82d91f622dfc8378009000a06140ad835f174105462b7815084f7124c643806119123ec45bf827b08a63e8a13dc0611912017c7b98c7905b23ec45bf906f0ede05420c2c061191206140a8c151191d061602f8f7318f231c40308c8905b241bc002849b088a13ac7d94061886a017c7b98c7905b23ec45bf906f000a3eb40c28455091a323c2fc8569191a0bcc63d808505ee034c0308c7106d609ec17c436b839e0e5464042f39ee631e47d88b7f00be0b64246906f08aa17e464685691f5a323c21a818505e6320417e836b072a31c4876808318e607042c4439585fa00140e481d1038631cc6458c75010641dc06985d90fea18ca1b5cf7318f201f42468fb116fe115402f82d920de0be602b82f885e73dcc63c807d091a3ec45bf845500be0b64837805705e60be6397865f00e10bce0e78f5318e1017e02f8c7c85db11547e942eb88ae101c15fcfd3057e197a15cc2dd203109d6246845120e906166428c7904ea31dc0c28c8f1f5a419a13ac2d900ba12042448009000a3e6c64784ab0962321c645807f0816241c12e867f0e5e40647f0865f202a32342208fd506be41e417c425d838e07447f68c74830b0b6417f84ab190e12c4645890700fe12042448fb116fe00d47f98c2b038e31d20b6c5410ac90546646805f18fa31fc0a8827718f20a0c07b8b7f18ee00d416c818518ea41bc2ed84a504ba05b4642827500d6197c35b8167041e31c463d8ff704f7168403f8c8682db15fc224816d0b36106c2b2427585b241bc13a843f02ce31c47fb905f001a347213ac20d05b241bc137c2571fde197c82f425d882e00460088c8a82a30544646418581f605462ed84a5099501b6207816c80bf097464640218dae31ca009cbfd18f10046244836a80131614642805f18e6002424c849319161edc643400980be31cc7a98c7104de03fc0108025000a0614645827500260024647827b0962034c0088c89232a428c63a877918f90046009818519160024647827b072a09d47a98c7104de03fc0088c7503861be2008c013030a322c1ca8585190a3ec47e38b7f00221bfc3348070802316146428fc70012323c0c28c8b1f622dfc7a98c7104de016413a8013072a09ec33d88531f0e321a004c013030a322c010805f18e601b463e90a319121614642800918f215bc1ca82751ea631c41378011038631d47d8901a80db1614642800918f215bc0c28c8b00260e5413a8f5318e209bc01080250022070c63a8fb11f262dfc7d68c88802709d40048c790b0a32147a98c7104de01b415c8c8f0ade004c64082ef05ea31f463d8f9910ee322435a86ff1e9501b60688275001231e40c28c8b0b0a32147a98c7101fe0294240906f191231f484282f105d605446478c7b0d2615bc03642b984ea002463c8f5318e209bc07f82fd05ee320463d81cf06c641aa13ac00918f206146458585190a001415c848120de0e546448c7d01a2421417882eb0a46323c63d856f0bbe307c13a42b98b0a32147a98c71001231e40c28c8b00be31cc07f8021004a0ae40e1814b18ea3ec433c8b7f04ca323c643856f08160bb47c98c890e861bec2c1902f18fd0bb606887c08573002463c8585190a0f2c64082b905de0bd417e8c7d18f6323c03e821319ad0ae61798f5318e20bb41af83cb19021614642805904de4064331852b001231e402f8c731ea631c402c826f0052347c7ee8c7b041a3e948b88c7705720a9c1eb8fd918f914ae21f807120cd0bb67a98c7104de03fc1768c8f04f637d21e5c585190a3d4c638800918f20164137836305da323c13d90190cc61abc1e5843f191a105483c82f918ed0f2e13780091ffe31e217cc28516fd0bb6176800918f21614642826f0ade3ffc179c1851916017c6398021004a001403f8c87095213fc7cb80d285db0614645805f18e6001406882ed00fe15c464342ed801231e47a98c7100b209bc80c86af05da323c17b8fdb18f50bb62c28c8504de15bc12d4009830a322c00482f318f601f413782ed18fa41bc7a98c7100b20be464081cf0d021c4413a80d1000a14aa13ac05f18e6161464284f309fe1da464340b989e61da2004c2750b0a32147a98c7107960614645839504de03fc01480b90012070c0e78c75190219e464790bf1c3919e625887c084cb12a475a40b9830a322c02f8c73000a01fc05c8c86801301646fa868120b60d7c37f800904ca15a43a143cb830a322c1ca805f18e616146428f5318e201641378021004a00146448f93094631d40e1852309e613fc33c8c86872b0084012800501aa120406984a3191106160c282819ee631e20c2c3cb18fa16146428185191e15bc3488f5318e200141ca875706be0a02348c585190a3d4c63880ff05d60bbc63d8c8106c61a44427418584f60f2c63e82f120020612222c56f00210f2e83783959ea631c40e88585190a13ac13780110ade323c0c2827b80fa01fc8398c7a830b3d4c638826f03a2161464284eb01fe1be2008d12b0022111202fc05f04f6323c7b98c791ea631c40e4807b0b0a321413780ff0042009400282f12002061406980fd1912) (ReplayFast.packedGroup 6 0x44123a2c32508011d0e0a084e518cd1ce60e181f08e6b0cc4668471189ae11cc1f684e684f71504144816d23ae0124160827a8d6b022415588848d3b43ec223469b87620efc5644691892a464a340c07f101119fe05b80c1041119ee08781908cf3358c5b74667805a0a9417b80b2807b00f406c819d232117e639986cd23ba15522efc23f177916261c383788b0f18f419185f28b0b171486d452b885e139a292c3a122c513c61d08355009a38d2255c29b072d129e1d581b689030e9c11e8e7688cf3bec1664445810e12a48d0406180c2338c66482a919b5106e2898b40882f2d245928b5c882b14242858eae87d30e940de43e78c06182c1bc419783ba065a1e5c32307f10dae4c0850912fd0c8629c873485f30b7c68f429f8b5a20ca063c2f9053e183c30280c7152e0efc1908fbf0eba1b3436d903f13ea0ea40a1835709e21d1a190c199044e05244fa83bf066a3f448dc8fcb03a200fc08090c682930ea489b40c7818e0be414f813905723efc3ad8f690eba1c8c3008a9f0a3a04943c085ad14fa0e9410181b702ee13ec23085a4818f0be414f8199066a0efc1908fbf23723f443ae814b0292147436686db06d627fc0638e1f207e060c01f88a28643180c14f82f91f7e1d7436d8320872b03947eb43779cba40dc14e836d8d3a060a1b5c6050f390c8681b83bf02ee45447e842f9853e18947df875d0e660be4530832112ae3a444e0835b87521814301814309ce0d6c21087de86c73a5c16585ad1e210c86312829f1f7e1d7436d8a4f1eee0c8431e8a391b4e0a6c5168f0b22ce3f440bb85110a3a0fcc52b43219eee18fc312829f1f7e1d7436d8a4f064216b4092851d0572295a190c3ab0c4a181474b8a2d053604e4684820313822f040db42f98c4a183c301915f0242050c4e08d471f910ae630187f3229e062415c42f39a7a05d2175c75d0d9a3bd41a342b99d1614a214fc2b91426180c307829f09ce04847e58ab0853f0a7c15c8a130eba1b34399842105d610b45b387390ab226a411383ab0c6618fc178c09f17150bae17580c916cd0bae3128a670b8239d423b8be7045a2f4c4d442b982860ae41d4860506ae18cc31f860309ce352c23d8e7485730ea43028886853f3d9c599428988e616aa140c7a1109509ee05080f11f4109766b1863684af1824300837684ab090437141d7891e074c397418585fa46920a8c0e5057101960d28e6280c3018476482ad1d01018615782ab1cf1017e17885e10655008607390ee80270e8471a401180963662007c5cb095616aa004c46d07fd00160028280800f46a40498fa4800b31fc00282d918fa0a246464005800a002464380071f81002624a8010800f126400840059ea631c4030827b00c23d4c63881d11916003c0038c7900be004c002836d0012321401091951f622dfc70e8679191d00267a98c7103a2322c0e48c7322ea447c1904005804201847a98c71039231cc007800718f2017c0098c7d01aa02f47d88b7f001200140328c7b1c764032032d1a9040a45c2030c00f000e31e402f802101aa3ec48248b7e80bf3d4c638802101aa02f47d88b7f0012001403e807b0156000c0068c7b18e601a410f91a90cbe3e94345814d01260f9485e4007801e3d4c638802101aa3ec45bf806107ae001c33280650d4a31d40e18f430a1a07da003c02101aa3ec45bf806900be000c003406587d231fa030c00f004202f400283d080bf00847a98c71038631d48ca81d1191603547d88b7f0e9e01c46418fc70e0e3212003c05f18fa3d4c638802101aa02fc7d88b7f00ae1cbc80c8ff51a4a197c357800700e2095c21f8569089a321202fc00f1ea631c401080d51f622dfc07c8c7503863fa463f835f07ce004c03e807b1f71004e7a98c71004203e463a81c301fa322406a80bf1f622dfc02b872f1fea197c01b8071190611548918c84801f3d4c638802101aa3ec45bf8c81039e004c814802101aa3ec45bf8f5318e232040e780131f622dfc8188f5318e232040e78fb116fe015c01080d51fea32047a98c710006003c02f8c7700c2197c7f790651f0631e2030c02101aa3ec40348b7e80bf01fc6438f5318e23204010805f18ea3dcc63c8363082a3fbc32f8fe71f81017e7d88b7f00f631cc0018009000a402c886402180c232140c28021095a0974645402180c2321402f8f7318f206140a88c71039e320400281c918e6020c03281d119161aa46478c8d004232242e7918918f60b6483781d70cce1b247e28c7f050631da0a8c021191205440308c8500be3dcc63c82d91f622dfc004800502b60d7c0eb865f1fde095412d80070ad221642248c8705d6320a0ebc021191201846428fb116fe3aac0eb4185804232240a88061190a017c7b98c7905b23ec45bf906f030a320c01b84571856220403f9024830b0184642840f00c232142238061190a129c643807f089615a4179402180c232147d88b7f00be41bc01085690a4a320c01b818520da1c2a0c2c061190a12840108569089e100c0c28c8702a2119213dc1c318e900860c28c8700c23214250800500ca0be413d918918f63dcc63c821302a2017c16c800910ee1ab480e8709053e119c279817d00410be60c28c8700fe0bcc02f8f7318f20b648378185190e01fc7d88b7f00ae0544340871100c232142508569089e100c23242f382a2)) (q (ReplayFast.packedGroup 6 0x3efc30b8a4c9af329345258bbd1469347e2e385c901a51a6e68f8a351a3e1a6c53b4d1f9a3e0ec46bc8a4c9deb3bd41ff4fc78a1a27a27e2c3ad0c65228e29c88a2819704f40654385827a0e127e0c50d161d3ee6485850d161137762598ddc9f6f23542868a429f67239c2868a889f63047c7d6c52b005d290646a850b14813e8e47a850b157d35be6b781ba96ff2dfc25a4fa18dda2c2a7cdc22d0e693e663f98473031636a462c4d4982c60f9a5fac3ab22de027c85c8d490f6e3562585d16f17ea1e0a580cb0b0a122c027c6cf8d13dd36de1d58db69ce32a2c58b8b151586291473889ea9f272c5c561919714891a76303860b0d393e3611689889927077c6494f8b9612142457f4f63864a3d8a759c50d121d006600c8eb28e4300643904db3803236ca26ec01909b9398600c8e609a1300646844c79803231e25e9c01917a5061600c81848c8f00643234bf380322fca3a1c0190e85111600c844487d700641f54585803216127c3c0192009004600c80109f0700647fc4e29803238a26b2c0191ac93dce00c913e9e1300647844f6380324252711c0191c452ee600c8bb89b3300646cc4d6d803235b26b5c0191ad5349e00c8d26980300646004f53803247627a5c01923453d1600c91889e87006489246a980321aa279fc01921453c5600c8f8c81a70064069402f803200ba788c0191ec53bee13f85f09deb3e3c2c94ee3a2121412764c019013e45bc25a8df91c4606ea75ac3db05360bfc8e94e77844e0bc2738c3b10c2e0cc47e4865d0cae465c0908177061207a425389828ac7151c2b14e638536169a35ec04b0d79385636087371eb2155414d85370b4d36de04f82d082ff027c0dd417d82fa05fc3274bb1803213745d8802e9b53006485a429f85360a7a6c1c473229e14147ba84df031d35be6db81bc880b006409f8d6e83f30b9c73b41f3880a109a052c1f9014a07ca220c48d088131a6018886898bf01fc03d8d829833182c2734149847a0522425c3b11b523d7a403c3ab05951e66090843c8f070eac04f82d28a4b0294035438f89ce182c1ab433d8a7210fc2a9916110a90a4e29c82928503204c303914e81970e4c1d087830a4a0e3c7e1860b067a089c62f8d270196212c14088070c5230643cc48078c2a185c4034c198eba1ccc60c85588f3314343cc4c5f8f06182c69642078726081a276c4ed18d238547a6438f874204f41c78fc3207531662d285ab05ee38fa276c4ed18b2317a656ccad1cc627fa6bbcced034a393267dcdd91ce233ec88e8d76998b0aa46624db381063db46d9867a94ab185452a4eb39ec6139a757c05d0936405a6d9c60d09bb137c26e802e883b10746d94e8b8922173c2624de3958a2c6c58e89ed17662a3a6e2c21305be0a726c6c3f11b8a01a26bfc54f0546169a6bdcd7b0392070c0e78de29af735ec0e081cb1b1935ee6bf8d7a9d030e9c7f24721810a1c8273cc07b20a539de06b876e9a2b02ec06784ca991f345464788f29cc7284c28e89f496572cac5b34e618a9a153c63c4e3ba38a18a271ac4910ced01a601980df00d1387603e82d72031386607e84ca80ab120c02a847e9b930a8c2a78dc89c1711cc1ff469d8d3a164a6c5c42d048205b2401c1771005361e1a0909e9a9b153c1124d4b82f6332269ec29b073534964ed88bf02f62722687c5971a1d1b661d886d919913486493850b168924a6494850b168d119e23385f09a3f35e45494c878a2a321a401c80307b934762858a2a97b726fc28588ba87a3020416642ef87a20bbc5ed4bbd977a0f72671cce3119d345664790969a1308cc11f802e991f323c48183bf11a5338e2858a0899b7272481b89ba99af0ebc1bc4cd18a1a23b2478caaf0a1a23c2664c3b11a6932ae6168a12991f0ed41d888e2991b07b46c248c98a1a2322645c6db1c310b8617282e11d1d32260cd8d84990f0ed47e8495192a23532642c3b51c3d320e08b903899030efc82044ef877e3eea267c615099e144c2774c7f9f1e112c62a83fe94ab185c3088a5498fb18543088b2898f7358c5af4c79825a04ec0174bfd83822ff20c2c0fb030931de0f38ffc986b11bc61a4c758c263d12639c1c31e8521de07e887698e318f47ca4761891a1d8202fc0fd00bd0c8e19190a898cf00c473043f183360fc23c8c3890f2104661a081188ae718542b94c2b81b645e21e2c0e507891646308859098530e8c6c5454b867e152a60fcf8f04a2120a058c0b1052d2ff606c8ee283ff07fc1fb43e387c60fbc319484f85ce213a342c6030d092f5e90f8f1497a7050409883ea977b411c7df4bb582aa05d25d0c3050b62174a5bfc2ff0966175a323c42d1ba21584303854509ce2f445eb43fd97020ff425986469683186c1da904f23fa18ea599c5370aa5293e0908d209303077c0c94907876234d40cd9196830b12940c248ad876a44e217dc2fb052d0f2e1d1863d0795228e309802308423f3c3ae8e0b0eb5221e1169206910301e402b80d7195521de2529080909f126c2b79012901316ac2d282f70b950c862d783208d7301f435c434b86620d2a3facc2911591f7e28883f28e8b05ec69a4207840e1d12255c3af095517e611685f88f8308b439986cd1d6615523d0c5370bea34542d3479d85121d6630387f28eaf0ed47df8fd10ece14bc3768d848e9f0ed482047478962) (ReplayFast.packedGroup 6 0x219e210812110cd374616d8e2a9b4b16547b545878b0e284a6cfc4531885320e2868b2c908f2f9c4238fae98032f743958847844e1e62219c5990865150e12291551da6150c21e47438b32211a271c0e91d1507d607381f48743374460040cb8742032a1b7c36f1905134627187428217042c268465180b61942340c05d0d01053e084814e9b1b12c48084d7985ba38d235ac2ff0d69315607290088043071c010476f85ce1dba0fac1c703e9191e769864694c7108c29d8552871b3c3c78c84511e4d032e1c68c550195177e04e85de8d3b180c34e487d812e21f226dc60b09b61364693835894b7296c2848a629a6b142c52f492f969a1424285892e86bb090c027835c9a5b1424692c50d12390cee3058d2d0675342e454850d12ad0cee19d81330a5635b2680c309209d09d6246827501ba3dfa590c8ed0a1a2aa2179c3a50726080c1794aff96422bfa67fc4f91b1932e66928cda827f0ea487c835d027e35b2645c3a9080a35b41ab4c55848a2e22608c50d15c1302e46d850d14c12fde3088638977313740c68506872b071c1ca431d863a01d414c4049809201340de458f977206f229fc53f23f6103c2c74bf589ba14022a2c247046e00ba2a1c5430a8a04ca2c3c9cf076a27720abc3890792055c1ba41859bf6161c0c283ca97b3132426380d2979b02fc067820897973efc3b386ed0eba1b6c1da8d451b4a413a5dfca8d00a92cae28688c696070e946054aff96562d120aec15d06e92bf60fe83fa957f088c2d44a8d8176342a543c4d70c1905167888d64826705140994a77881e3152524c52903c2141a022c051008928d628689108c97135c3254a2983ce034a4bfc10f0329226628e889090bb0e0441f4133826600ba40dc3411bad1bae81f86eb209d192e60890ac894f04c400c4397876a0f3a0bfc01705e2192c0a1c017161e3acc00b8b0f163e2b1c5488a4b162e050c4f78509160a0e5c29791ff1a260bfc11387831f19050e00b8142829317048ae401782fe052440d889912fe3efc3ae875b0db6005c7d983bf1a6a1f7c0bd8aff0196129a00bcfbf0eb6239c42e87df002d25fe0bf835a913305fc7db481b82fe1a6c44c897f1f7e3f4440d875d0eb61d9c36d87df0dda34d400b817b157e323457e497f95262b244888f65232e1d7436d819f1a6922665268a2911aa28d445681ed1485206e53b88e717962a220bfc17f0c97374c0a444a7877e3efc3ae86db13ce35145fb8683044e25fc14d832282ff1a6c0bf84a71036192c5608fbf10ba1d6c28a87df157d192e0cc864a90371a6c0bf84a715121d7c54244a795262c645648f65179a1d740f486db1a6a04e40bb81b7094e0ea44c58bf713e1192e19a8f6510ba34fc45691b90eba1d9c24e86db0dda39746cf904f05ae192a36cc3ab220505fe34d8a4d14861d7c51f4149829205fc178cfc1121d05fe0a48b1714962c7c0bf86d913de2a446ed8b050fbe1b2c81f822705e23e323efc3bf1ed2409c7dd851106ca34d236cc14902fe27bc5488b170db22c1426b813909ce108439a84731f1a2fd489e46d982fe052456389ef15222c5c5258b1f077e187409c8af90a3a18ec6898777044e3e847c6417f819605240a1cac702860ea45488a4b163e0efc30e817f09ae139c1cb81e9037a06dc23d8177227a40dc2888bbe872f32e436c83778a220d960bb83f282ff376c582414982fe05247d983771f6e0d6c1df8fcb1fa21d7428886db1a6a05dc1f98a8d077e3f442888fcb0eba1b6c69a817707e61b3419a83650a16068c1a489e686ef2c6452289eb077e19747e881770fbe2bfa0bfc19902920e5c1d2881b1132292454383bf06ca27b432e8baf188e05dc090817f130d0d961df83350c2e3f2c8e38fd10eba1d6c2da85110db61b5472e903706ce0d940bb81cd0212084c1bb4a8793e23a443928e771315292652689bd188e1c9473b895291332c6452289eb077e19747e881770a220fcc7c5481b9516272c5498c470e4a39dc4af43978332052434d8e711f961d743ad86db0daa206c44c8617066a34d41cb836706ca05dc16f81c90212084c5248fd10a220dde1f983768c97039432543779fa234d427a89e7188e0dda524c61713e22b247e48e91232e04844c581e9094d22667e5875d0db629344de8d79188e2ebc70f81e912a604840bb84a690373f2c3ad86d51ed21a6c547881b1452272c5498a77079e185c3928ce11fa22e0c8cb86570b6633fa0a4c0cb02910d6e488850d1621052634d835b0c2e052454386290eba1b6c69a817711323f4428883f314922a36486817b160529265d482f91f45226636d8d3512222b240cf919686b73edc0a4c0cb02922a1c0a183a90d36185c314875d0db634d40bb81b703d22f345648fd10a220fcc27a8abe82932a1c5ec8ef3149a3efc3ae873306b6052444c84d717a23e620a4ca8714922a3434d8a4d1f7e1d9c376875d0db628d40a183a91af2413c0f48309036e254c0bb8d0102912f660a183a90196291458c83bf1f263efc0f4875d191606da543ca8f01962a1a546c1431d012a1e5498a290d362f645468a869d030e347404bd99f7e1d6c7b4856715110be61df83350c2234fc7b28bcd0eba1d6c3b3885d038e1b6c36a86ed093a39741b2904f01ca0be2589cb130b5a382a546c3cf175216b47058a8c95ff2f6457f4fcb8c56))))) (q (q (q (ReplayFast.packedGroup 6 0x22de88084d71ac9227e6568890907f36645fa480f8c0e37ec27343cb870e0f2a2e2c4d70b8a2a1a3c6c01d028235ba35ec5291b3a12c42f8467f870e0a3a0b0c38907ee05845e746799ed227545078a25077e1f7c64e8fba8397474481f91310d0600fc08181cb1df1199e4eb89d310c22722310c4211b5517168878c7a8b2311cc40988090962033c77145439d7a438a26dceff1e06115461b448185be08c223ac1e101a50e1623988131012358c25280548037083473e801a870737ac6d443579fb6407c6e2435390b247b42d4434f8a8e3bd2176c46d01a509b61368a530c3e29ba136c6210c462cea121cd2d1a4108d62868509124104f628489a082672f642f9402b916e14344d3400f801e04dc099400f827a04cc1c1848122ae08d4121802b001e308a133cdad163d08f62188564801f003c2408132801f150c00740b1806a0bb2007c34f001e08f42cb80b10c4a098c2c542578a6e450a11ec385048608d40078133069e032c09b8591027a3f0c1a98631005618a43ae87630eb61ccc39d8f69047a095c2e28267071e199c774426782aa206c6e68dd484af0d5c23b84750b523e9412b423d884218c4113824f04ce09b426d8de70b5a11dc11e84750a6e155c2ba8b728ccf3bac12b45ed8b0a169a26dc26704da17b21c7cda90ccd0dee5e28dc10a050de62398900801f04cc19c834f001e18942a3860d027a437c26d400f82660d3c1c2823504860de4762883f067204f479b8bb902aa427c0c980cd03be372c007437989ae0e1411a8133069e20fc19c80cb08e61fcc8a7838f222218041bd837904c23702015d10109ae00ac57f802e870b0e14099459d8aa610846f544599a3e169a1d3c537071d0e46258880886b3332417d8f5e869f0e0c099433b8a220a02194cf331e163d1a17dc29b02ee1e72135ca7f0fbe2ba2124c18b1b51091605e8d63157d054e28885ad0501050e23d85a882670e44058411f8b0a2fca058c133027a0d4c210834f048a032c1e683a90c6202c408f8359044e0a1413e826b0bda17cc2528bbf0286020c04280c11a22440433f85231db619e468b880f0f19050e09e8133177e0d3c05880cb0752047c1ac8285044e0d4c1d38043048a108469883cd1a4e03fc0b78edb0b39047e3048ee9067502c60658133069e04f4122814306a610bc2108d31079a0e9c1d48631177e34e4313889f09b60cec1ac860d044e08d469385371db62bfc17d80b102c61af408f8ccf110502c60ba911102a60924058831906522f6402a42498a42089c210826d126612cc23e85db194e116469b893704923d7222cc75d0ec61ccc381855708b2245648a843f126124ce29083571f5e16b44998248913f344433f8174831b063408f459d9aae33c43398e5685f711dc2ce8356848b091444f860906b102c62f682fb01612efe09983a70b1a0d3a5dcce2901863bea1a9cbb906a5030e2a780c2977308d41218f368ccf199c017435398320d621a7c1331e6a08d41a78243048a0d4c11380cb1e6e108476d8d1a95ff11cc8a78bb91b3a2efa1a7c235074e151c1c784730a423e3c06582450286334c1a78243046a0d4c11383cd07520064788842108ee18343078f911f5e09244978f6f15fd3ebe2f582851e713e464a88f6f14e93cde76284e69e6b04f41ac8cd30675030e6d480c3010a2f5a68dc3cd0b363c1a229cbeb08a6390a1e9c0d107a52db668d8b6c99ab1534333c66719a93cce5588ae50762299a77dc80901a2003a6b1c0bd017e172a061cda90b3e030c6b14edb92a22e2453a4c518bb218ca5c4ca711edd08f631b855915fd04ce099823d171130e66288f3708aa3cca2f5cc4f1e62115479a438f8b5630e42d243579df617aa099c13d06ae18245c48235019642cc23a8133071d3b163038ee91e21384657f8b550a122d9a6b8cb7b16d2146459d445388a639122c6c5971b4e39d42e0858c970f2e1c5f544759ae21692015c02b08e937662e585a69adb153466a400f854a003a23ac475120105760ae83f69ac715345eb8f910b95335623885aa99171dfc130800e98f733542814933879e24ba3c2cb650a1a24ca33ccf391bb23b1470890ff1db509266b1867918f6144c5a1413f827e08e41248c8a8a6b12e429a441199a636a21aec1e11a3d04ce1ae8087082204ca0c2c1850f09315e62b8c0c826735b40994fa19d0a0ab47684c579d3a1154750400f801e169a094cc570252317261cc2f705492f5e2d385a9010e36a20c2d1cb03092e1e7d08e48965f467c20f4005806600c40024b2597ae30e45c38c3e8837310c79384551e31105e20d841691bb143446e413382660d5a20bcb2f16da147420b441b964a106c20b4c39a41e114461c4fa383ce441406883d49f43115c7214f99a4123c92603cc070c551e6e880879a9f2730d46b54f8da2fa0fac6b24f7f8c2a18444fe4c89990a32248224f73844e0ad27b5c1c51fd5018e0318bd49de73b4c21e9155025a04ec7b94a2ba07e28aa767c2270e493ace1df8b829d1710f42168ecf04960062740c50d11950ee60d390e085a3021404082d081270804049414b8772052c1b34e71917a142c4e64bf397e617c2460cfc71181211e314875d0d9a211a2b0c5950ac1222e17f888a9c6b0a6c72e4dfb828204c47b94ddb887a45540a081311da63dca6ebc4b51b3235625bfcb7f0f05) (q (ReplayFast.packedGroup 6 0xc442a3814909ae0ae20a4c1ff0c5e016c18885690f4a1d6c09c8d310ece1bb43b1865902923a441948359195a19e47b78421196606e430184470ac616b4681812512f50526317875b1ed207fc1ae85090292258c4b982f912ad0d764cf898d12a90c4602d86270622135c2398bd10fe631640c5841086231d9c37687630cb21d6c0ff83111d220d6460289e1141a34bc50e43598ece1bb43ae86db06b214244df89cd1096276a1acc7670dda1d7436d89dd1382212c4e743118ca617b428489991146258217ecc430a8633b209fcdeb1bf211c409f41ff801e031a0e5cd4310e106e6068846d157e05e623684a508fd050e15091d2818f016c76a805b0406016c0dc83a50aa24514317875d0ec61b3436d865906b206f40db80950622050c23d801707fe347c0f0817909c2151c2d5829b07fe16b40cc8c59018e07fc092850918a632b40e58a9483ff2e745b641438622016c1d283591a46050c0dc855105fa139c00c8603019e33541d29145002e3454223847f071a158c2c085a103fe09fc8f9431180b60e941ac81b7037a18bc3ae8733228a189c188842108f62ccc62c8809019e36fa188c05b074a0d6466a91450aa20c4417e42b988e60ae462c43598272016a188c0170b36112c68a838c85fb067c0db414380b60e9409c81b7207a324c58183d51b7e0bf40a184e6833f36fc2734135826a348a0c4cd190bd905e623981890a09052e8228a4f1c3d05265378a1280b7003c188814906ba0a9c02d819f0c2e1cac315875d0ece1b6c376814b02f2241c1dc850d156105e630b862b0eba1d6c36a872b17ba08ac117835902f2143457241798db61c9c1978617077e2ee472e903719c20d9c29b8dc502f21d4c08586ba86b3143453e414b8292185c31587670dda1d6c36a8f690eba1b6c395832f054e323c67083a70ace0d647af8cc90e7e14e460184f70295159e47988ef0f16159a1d3c6170c561d6c7b4890311ca0db447f419f80b60d741538311033e084e3ae862e833f067c10983a71a3a34d42d9caff1f7d0e9e10986db0292323c46888e311ae3f4427a8e1e842718bc0cf87670dda084c1d38aff0a1a299a1d3c733179e28ca16fc2571779084e36d86cd033e052464788df11a2238c3c483dd07b63f441e78683207e039418281c70b6608ac35c419f8292234c2868a3880b70d741538149062221d4315875d0eb61d9c36d8f690daa1bb42e283a70cba39c47af8cc90762381c19a8df107ba0f6c02d821305be039435c819f119e232c2d98bba8cbb11cc1ac89d513ae34fc4068666874f278c4e48cdb074e2ee40bb87588b8b052443a862b0eb63da44dd89c713720ed444883cf0a2216b41408bda8acf218454f436d8a8e2ee2194c9bb138e27144dc8d011279052e47489131ebe3324703814b1b8a040c1b6431182920d742e285670b9a24bc0a482a7062214346478fd10ebe145448943119f7e1d9c376875d0d9a05241948d471fa20f3c1a3849d0cba0f6c1ee80e505ba071c883831117661b0c41288230e5d197653e8a3911f62b5c0bd865c8acf21d431587670dda1d6c7b4875d0db60e9c3a285671412275c4678d4b138d159e2b38c8d1a822ec23a2c9ff065227044628745139d159e64788bb0ace230a2e2c4731cea29c4315875d0e66135c388913d0fe610840f08627166617120a9cbbb02a61e02457c5390ae50e9e65c89e286bb1e9445788b10c561d7439983a706b922be0a487a50c561d7445781af09ae453c288894f1fa122be3998c47074e306a3d2c6110c2e22bc43a435d9d22338a0a4c00f029223741d18cab0c660d7439282271de224bc28684d708e61fcc8a78ab103c2228c43e8b6b1a3e0ffa1aec7a511e6238c5ee8227114621f449c892f0a8e135c3f9914f06ba204a480c29b0739237646e814910ea18ac3ae8ce30e660e9e26b84730e2224042108029074e154a2f6c9a312ae263c2f6899691bb052474888b19352143445c48af9d22256a454c3af18c920362d683fe8293003c7df875d0db622a40a48c1b1d222f7411381af07460c6c1658e351dad06be0d785090a1622c20d7c9970a1a22ba0a4c8a902923efc3b186590eba1b6c36683d717e60a9c1d18a5b18361c94113880d11ba0d8c14d8ed7208a44c40d181af0a12235a406cfbf0eb63da43b186590e7614e462d8b830b5e2e6c42a852d18c2074c02e880d1ba1237646e892897e7342c6238c1a91533efc3ae8733179d229e2a38bbe8293003c0a4863d1f2a2fcc7488327114e1434285899709ae22a25f9cfbf0eba1ccc60d8bcf89ae2ef412b8710931b265c4b08c81131922a631e87f3229e078435e48a79f7e1d6c3ae86db116222cc45488a70a72300c28484cd115e1fcc0bb903711552efe26b8bbd9026453c2d68d5a97733efc3ae86db238e39742d68e62976307b45de41858b2e06125b9c3af058d2bfe3ae87670d9a1b6c3768c8895d3151c6b2497b93c63a444bd4a9f97ba0cbc69f8d891a660eec3c08f9d0b66074460a91968bdb14e477642f5819a0bd42f64a7fa2d22a7a537ce91135105262cb814894a714e462449d387563b22499c60b1b651e5e2ed879682fb01ec0be49319a623ec2268c13109a1042e02c810a8b1f47242c7492181ce3df2438c871176100f60e0803c83ff0e4c0ff46539a1a2512276c2dd0ca50e3627681730719) (ReplayFast.packedGroup 6 0x199433186a503de39041728bad1b221c846c7473f84060e4c1d2808709523d8c0f383fb9abe0fea2e5c5cb01be038c71645cb80ae01c433286630d4a07bc7138e2d1bbe172c71840c79e1a031c25c873f1489031e53980c714d11e5e27985208f1b05946de44318a7e3b4c21847598b3635422c7c1411e210c0e58e858f121a2c6c3ac8ac501960c0c3ac8ac5019627b458d8fbf0eba1b343cb82270f191e5e3ac8ac5019627b458d8a8f0f322eba3accb1b1f7e1d74366800f13da1d643c6d03f151d1d661eb8b1b1f7e1d9c376858f121a089c5478de3209e0a6c1548db7130d163e2868b0c895738bc3a74303962a2c744f68c47130e0c0c1138d45151d0c0e04f8db705362e2c6f142eb8eb21e3455e84ab15e60bac31e8797064e0c0c2cc8bfb182e163a3cbc79705d72bdc57d8af905d62bd47df875b1ed21d8c32c85eb15e11e5e255874315e51e3657d8a8505d6341419883b50f1a2eac31c82270ee61ddc36d86ed0496354c827890505360bfc154880712f91e362558af30b5a20cc14d8bb315f112ae1758af51092211457d8d05150a12ac57c8789876a22b45d98e91079e3f4432b80e5038e0b8c2d78be489572a1419882eb0aa22bec6828af51092211455e8af902fe18ac6a28c470eba1d8c113897d070e1b6c32c83a307862bdc3ba84ab06450f0e44e85af0ba20f3c1e18c608ee340fc368873722d51d6600789e485d72bec3c48af705d60a9c3ac85ad1092211457c861118c20f3c092862b05b6074c3b186590ba21dc471547898b821d623b8c3b515090bae4be800f13ca0bac5798afb188e2be2175c53f05d51d6657c800f13ca1d644be87711d222bca3b8cc4d05d7003c4f28a3f065e0bac57c8fbf15f51d6612a8af9002e1d163128263069d1cfe4de822d12a5092e37686d30dc2322211dc24b047600ba002c00500d5063628c8b4082b305640c6472180ba01fc24990188cf30b6469545dd934207b44ba451785f20112126cbd115d1086610c800f049911662a384588933176c68a448b88aa3bfa137c57f233d08362458770806b3924071820d00da393c17380350ad209ba01ac22700ce45d442c8e4b1c8e126469c807f1c92123c01a80671c862e1c7558e092086197c28b84af8dde06ca24cc24f051e0b9c72784af0bba3dea00ac68b0dea13ac24c80150b750f9e01b806b1d56037c71641d981a642840ec83e68ccf33945c7845519d1197602b805d1875194e7cc8c408b9701ec32144a5894a172a1f7c3ef1ee9189e74e84991d4518665da802e825330cc094845508ae3cf229ac88b0a690b3668482cc8bdb21646f28d3908fd0e162a083848bd7316c2968b9a8b8b166460b83270c7a0c0c5fd858f8a821e5a2c5c5411b4a10c62a0842d1de6332c1238f110032062463c416d99aa00bc2a2843102d914d67df87650e5a3f4445485348a7f18942ca82630a7e439a2adc5411025150e2ad880e88031ddc82043f99eda36fa1acc3591a0508162a183a508020fe410283c70b03034c2c28be1157d159e30c863a89070cfc24143c387820f0c71540c38186113a2a1c3a507922bf210ec33f04be08748db8d4c81871fcc0c580c28a0b11c46fc4135874a080c09a42f98c4a098c17c44f79f1e307c24241f997da32dc7138e5103f2396226cc4d90311120e1198dc8889f453c40982890fe62a340f087208823099c5bd43d5852a05941ba4367a29e11cc1b343d18fde14243f343cd84c62fe21dcc46d157d0d662d68e14863318445f142f98b2e162a17ac2a303950a3604c878c850701cc029412f825e375a124c3af1aa9024e09c80928403135c61a854b18f23eb209dc1551b0e220c0ba4053813a04ec2178052831310a40598471165d052601782f5178a361a08fcd6d085211c41608484813702141e8404580b6011404f83ab02920c7c8e982a10136131c089c1390b1d026e022814900b60c7c3c1822723a612d46ac84210b4217bc2cb8b88808b052408f858d0c5e1d7439984c900b606248808473040201142c284d702250116239910110262afc2d4860706323d6c283818b1b52026c02291d6840311cc2ed88130c0e14dc28390cd035a450c8eb41898292047c26381ff0b1a335422783cd0c5e1d6c00782f90a4208040c4816702e2370c72a8f391e62176c1418277051a3a247548f3b189e3d74173849b0f3e3fda100c1ff079a1d6c290818905f23c120fdc42908e211fa08fc05b1842003c0a48551027234c408f862f0eb61634225862703f6092429081891e9e3d540b9920b002d07ee317875b00b6189c124852103123caa08fc05b027234c461081490b2e112c313835903f6080408f86330bb2179412481710c5e1d6c007852103123c947728f2d1e2e05bc0748c4108aa202c1d3d06900e10d660a4859700b615440ff81390c4e18bc3ad8d310896308400783cd002e0924290835905f2062414685ea831332b4748818913290926880847309ae044c62c824918f50d6629081ff0c5e1d6c1e682f91c823c147818cad0a623a442f642f983fe253c17c8e9106b106c636686db0295047e31881b10906021c236811e87230a8c6db438d8c0e36a40c587f286cf0e442d2435da0fe38ca0a4c00f02910ca6238802e862318fc7bb42f9980a1c945cb42b9a0a2319a0dcc16b02de45ba0a4c1ff00b618fc7bb862f00b6))) (q (q (ReplayFast.packedGroup 6 0x126c07e8e9305ba03dc60680f1199a00c403c80d520b603ec71281c7151a3a8a1d0cc0d1d42315c22b84491d350b9623983bf05ca16b414085a90a220a6c7dd904d1cb90e7630486010a9e167c7c18db684ff027c8eb82f508e6204c6bf85a90c0e182430082a10fe609fc7c182d286f3156c2d682e486e306ec14d8bc0864b0eac7df88ad076a1d743b381e90db61bb488183db05fe05dc69e91d2862f1a242998b9886274114365902706620eac6db878305360bfc1ce8b9302ee07a488142fb876207e217ac18b09be1fca04cc3ab05a60b2c04c82f485e70ed40fc42e58c3a0efc31c87730db6397417d9036852711ec283428783ae421a13fcd591e7e140211dc277026209fc2a08b851da608ec1c8802e84ff10ac28242779da63a2a134cda906cd06060c08ab883f307e409090450d961b3481386e91d6a1a0a0fcc09f075645bc0dd81e9100506065bd81f90301092e26b837883f3030c57583b5068609a417f824b207e2edc36886cb05361cdc7b481f923a626c41848b790f4203242aa8b708497030c57583b504ee1a0c370824b16d109de113826905360aa44d88db7068607e2134c34301862bac1da83db0dd61ba436686db208a1a0c090829b044e07e46db8d3b087a2dc2125c0c315d61ddc3a78b3a83f3030c57583b5143e24dc12587771ae2159a0f1cbd91701030e06181e3126d030e5b4850916ae374c26b8bd10185078e2868b688303003c50f40c7894628a2057c9dd141e0c244a240a98c260a4c7e74071801e01c40548a1b07160112054c26904ee44ca038c00f072609a413b838b22661844315875b0daa093c02289df1386381c4e8403584060e4c1938071015202bc063827f04e60a2c5c3870f1c2e2fac01a8e24818f02bc10183931c9902be007832706360e4c05480af051609c48dd827d02ca06041d083ef07aa3c9c74a80c71d0d06060c0818b0a41060610183a50cf902be1f18327072601c4054819907ae02bc24484ad0962060402b80df03c607140f790550d3e000c39782e90171078e0c080af095a0e4c19380710152122c7814181872630dc05784ad07ae0e4c39f8071064e02a425881e301ce06640e28fdf0d3e19746228c3d0302449a0f1c393064e02a461f418185ce0ba46078273187102be1c980ae81733ca462284551e3502a62518e1880e30c941938f81015201c4101839317d60a2c72640a980e20e4c0548181017230ea0c0c0a905160e4c78c84ad0302079c8dd8f62830312b4057c203074a0fea054c0a900e20e4c0cc832707ae102c0c0810d1c6602bc37d86fd0d4a3f840f18fdf038a070c0fc8c36821b0434145827104fa3a1c7528def1e5d0436622856f188609cc60640af83ce0c9c1c980a90302102c038819907ae38cc37d86fd0d4a3f8405781e31fbe070c0fc810d1785078e61f8f2904e209f475091f11d0502be1af80af1fbe30fc7948271109e3a82057c35f015e070c12d81e303f30a2c3c641e397860dc46064181a2da15a471986f70e120c4a05cc73f0e0e11fa054c0710e7e0e4c14340718e7e080c1c98199064a0c5c1eb80670e4202a43cc80710cca1a940c081ef038a070405c8dff1e02020c87686a9095a3c8c789876f021a0dc474f40b98726080c390879900e2199435283d7033206040f781c1038a197c3778fef01520c6c0f180b90a41078e0338393021a0d7c29484ad1dfe37f41b88373097638f474e8fdb1d9506061c982030e421e6403886610cda06648c5818103c612c47b180811969078e10183931c9d06060cc839304061c843cc80710cc219b48c581811c8a32d425680811ec5060610183930ede38941398e4c821b043417940a98e421cfc10181810152037c06b80e31cd632fc0408f63095a12c47328e6f08162e940f18e2d04e639b20c0c2030726019c0ba872103320c9403886610cda06040fc82e5010606ac7b186a90b9612b48c58cbb0ede32bc1398cc085cb07e40c080710cc219b432f873f0406066418d83170c861d1c3d28823101a0b92411d18b194520362e580570392449c1718223231632c23d2c2030726391a321c1f900e219a438e865f0d2e080c390873f033202047b18489095a190c7358de91b2212fc0e490ba8c870e4c10180710cbe1bbc1648e4483f301c433286a5072606641eb81ef18e607046be80710cca1a940cc83d718e60604330866d04060e4c03381750e420c9404181ab1ec61aa4256918b1942326c3b78c9504e6327a0c0c0710cca1a94330866d0726019c10181750e420664192831707ae3c2425684b1030235ec0d581f918e607148c58c9883f307e40e782e5a31632420fcc06703f209cc72b418187260c5c390832504063c2425884ad091201c433286a50cc219b432f86ef00ce05d439f819907ae07bc0c081ab0b960b9472982c91ca1172e8c58cc285cb015c1748881224e32f20c0c0710cca1a940cc83d703de0e4c18b8721064a080c78484b1095a198c02b873f05ca172c1398e570302317c6c986431b2d1c8639f8203072606641eb80cf037e079c0f081e508fe1c1c3cc80710cca1a940f78e4107ae01c433286a503de197c37a866300ae0c5c19381811b22317c6c98d8f0c8638cc7a88d9683030f5c03886650d4a07bc32f86970d16198c7228e471bc21c847f883bd03010b96172879981be038c72442e580e2) (ReplayFast.packedGroup 6 0x1e00380751819056e7498e251d320fdc83e4151838a070c74c811786de3682008c1a50571001e05b8e25022e36840e1806700ae000c0278ea101aa1c1c74e848d03ae03bc74983610cc638747478221000e01fc03d8e9f1bda046c00840078006019c05b8e250e0e3a740eb80ef1d26015c08b8da10386013c750848d01aa0d843318e1d1d1e088430580bb02b63a640a88ea71b1a046c8f2800682b7019c05b8e250e0e3a740eb80ef1d26013c750848d00ae315432f83a0822f019c02b80b71c4a000c07b804f1d42035405d836f022e056c74c833f02be34a4019870700d63a7432f848d03ae03bc0088e9301f73a7c03f8c54816f02ec05e80bf1e8633340798c0d016e3d2c749800301f6086e15382af055639cc747821b05490fee27983fa87df000c302860b017a0a9c15583ee87f706cc74f43ef9c7e3a3a1d0cc0d06c303dc83042b986c234a2137c67b1bd9000e546800283af3334606804f1d42123407b80d507aa1c5c25f804f0a663a82078c3af07b231541fb8834816303b471280ef1d2603ac606804f1d423a74246805d01ee035401b911900d615a432f86690cc61bbc38e80b10b9a173c75390771d320714801902b1d1e168474f40b1809e3a840768e2501de3a4c246805d01ee03544958e9f0f6e37b403d81c102a238740784003817e000c0588e9d1d4a09bc226869d0af502c675180b11d3e02ec05e80bf009e3a842988e251e86333403c80f3181a015c07c8e93091e03dc0eb82ab1d1e168475382dd0b9e35e4405851b0b7a1c6a0ebc0bb017a02fc0278ea10a6238947a18ccd01e6303407dc0f705721d02058c04f1d4214c471280bb017a02fc7a18ccd01e63034247840b01ee1194005c4490e15000e75180031d3a002c66680b11c4a03cc1d040b180f201740278ea1091e03dc06a81d70162013c750848f01ee03ec60680f51d260b5c747842b0e2e1c5480a87090b423a7c20588530d2211a42758ded09e6065c6d040b19d4e02c474980f507410f5607b844883af008484340b180f201740278ea1091e03dc06a82dd0b9e138c49087150e263894336872f03ae39e407981d11d3237b46068da100620fba005c0031d3a017475180f7009e3a8407780ed1d2638940058e9f00fe02c475382dd0b9e2482058c0eb181a013c7508ea301ee0f540588e9a87ab123c81140b19d3e01fc0768e25038e03bc74980eb181a01740278ea101ee02c474782d70caa0f5449040b180963a7c07780eb181a013c75083fb01620b048448218816330340588e7287f7013c750848f01ee035432f86690dea1c7483884c507ab15a42e68d628017002c334871d01ee013c750848f07a9002e0758c0d009e002c7504003809e3a84751848f00060fec74f8455199a03ac606842b0e2e198c005c47b00151156751800307f63a7c07d8c0d01ea3a4c16e82d701e303c475344498cc6319a1fdc04f1d42123c07b842b0e2e1c5433187090cda112474980ef01ea0fec6664449809e3a8416d82dd1d321124666848b08aa3a6a245c1b30f9e13cc27c8199130237b222ac0bf224511260758c0d1d4a3a9c0278ea100da002e7558e9a8007013c7508ea3091e002c66680eb01da10ac6068e25009e3a8407b80d5000510ae07b804f1d420f5606a84be8007015c38b87130cc60084001806a8017013c7508ea3091e03dc0058e2501e631a460643a1981a03ee018804f1d42123c07b8868801701e40278ea11d46123c07d86ef0042002c7c782c988ca3a7a07dc0f7009e3a8406a908681ef3a9407b804f1d4202fc164806d0afe3a6c1d0885901ea03ac74f8e93199a03ec33583b18dde40aa164c0f7017e3a9c16491231d350b261648ea3009e3a8424880d508ae303407a80eb01e63a4c6668e250b9e03ec29885488593013c750849101ee03543838f8f1d363a7c22b807f181a05bc07a80eb02ca38947498ccd1b4203ec16e805903861aaa07bc04f1d42035462b8e9d01ea03ac079805d091a3a4c6668e251d4a01e407d866d01ee3a9c16e8297a0ae03f60e1820e81ef03d4749804f1d4212340758ccd01f619ac37780f705923a7a07bc0f51d26168474780fd01ed083e0b28da081fb1adc10740fb8fd603de1428e7281e31684747404f81e203dc6668c0d21c60ec475380f701f638940788ccd01fa3a4c06a86610cda0a5c7568d29181a00c41ea874b009e3a943f5808f1ce60a9c155855f04323a3a1eac26f1d490d860cc819d1bda043c1b0429787623a9c07b80fb1c4a03c466680fd08563ab469483d504de0a5a215c1c7038a3a8c63b8e9887ab3a7433286a507623a9c07b8c0d00ae03ec71280f1199a03f474980d507aa124c3138e9f18ee1edc74c8ded07b243c21eac65f00f2315474c8c771d4600540af8da0876303dc60680f1199a00c406a83b108921d2c03584491d3a126c2158ea301fa3a4c16e80f7181a015c0788ccd00f203ec71280d50cbe0f5439781c11bd911262158ea301fa3a4c16e80f7181a015c0788ccd006203ec7128f8f1d3e125c67e8ded07aa438a215c0fd1d260b7407b8c0d01e23334018807901f6389406a849d038e416a1fdcc6718190f56330866d0cbe03f474982dd01ee303402b80f1199a00c403c80fb1c4a03541ea8c550e5e3a640e18da107df0454046819923510f5624b8e9f09fe3e5a1d8c2511d3a)) (q (ReplayFast.packedGroup 6 0x2040018e9f0926102c37a844300ba01fc000872f05aa034c2588ea70b62130201ec0051d3a0044694806701fa00f475080bd033637b40f080031d3e148429484f309621da4047835c817b00f401c8ccd1d42039c07e80031d3e001474e849300ba07a403f80bd1bda078405f84b11d4e035416e8676817f020407380031d3e102c249805d00fe000429180d309e60b5423140bd82ca3a840088d291b42040403380031d3e124c02e80bd017e023c21c8e9902b6216c75f8e8e817f38cc37b86990f2e060a05ec1771d42019c0018e9f081601fc0088d59036e0e9405e8ea7011e3abc16a82e304463a3a05ec4391d320dd434d408f80063a7c205805d00fe3a9c0868d791d2500e60088d29034a00e201ec02102ca00c623e808f199900860018e9f000a3a7420584930062110c01e802101be039474988770219008601e84a300063a7c0028e9d0926102c74d80210d421a3433080111a52010402e807f000201ac60680fd20ae0b540b28da10202053405e808101a6031c0f08e991bda0edc81640bd8006121201ec0031d3e001474e849308163a6c01087150cc200c4221805d03d201fc75083e701ce24ac60682970b9a15a416a85b110f23a9a018c0031d3e001474e840b09261bdc010c70900063a7c3cb8468800f29242904005895a111c20c80110e0e139a001cf8f000633340038e25002234a40d28039000a3a6c020803d00623032001c0bf002234a40038e25017a37b40cd81c100f6008406d84791d42021c00080dd05aa034c0f38e9905d2000c17040dd891a017407385331fd502f606d802103c215c2010c4791d42001474d8451091a001c71280e71d4614c425f87170042405405e8c0c81b711e475080051d36114424680071c4a039c0088d29095211ac75180db038e14c40f884bf0332066c3898ded002a2e9c6d040db817e001474d86a30cc63aac60690151d4602f60278760800f02f466684791d4202fc003848d01b6001474d816f181a3aac32f868b0cc6038c02b80010b763a8c3db84451bda0b5403d81c92031036e0088d290202001a018c74b006102f6002816f017a3e3c3a540bd8022001469480bd1bda06840b78c0d1d36010401840bd80f2004469481631b4204041328ea303a202f471182d51f1e3a7431384eb0df2035c06d80d9981a0356749828b1d4902f60b18da104ca3a8c0088d290202001474d8ea1017a02fe7c78e9c817b114424680b78b7613ac34a86ff21b900160088d2908f633347c78e9d08ee3a8401c80dd034a06847128ded02de303462b80050cbe058c6d0801504ca3a8a058ceb100d500e601c80111a5202c405b4039981a00446948ea101ba00e486840b79d4203740088d290072463a058c101041d02462078c7e811f004469481a5007236840809059002234a43378792807b11dc23c808f1d36333433786710cda01e406c868f0d4a00f46f68ffb012100f60088d2902062ff4284803c812302440f084ff20f5025641d8da081233a7402e80111a5200047518627038e013c82b8d9505aa36840ee8f86811f00446948479011b1e4c6664065802234a403283d9199a07dc23d80fb0d3d013e275820e80773aac834820c806f3a9c16e8e928063319c06b837c8043039c1d3401180223a842728e9b004205ac60680371d56198437881f3084e3a74203811a8043115c0b58c0c8023139474d816b181a00040b48e2500221d2c75284a10ff23792008c0df006e01ac33086f103e6109c74e84031ef1001e0b18da0800716847534001800233340758c0d00ae03bc74980071d46023c71281c7009e3a842988011091e000c07b80d50176418432f86650cd21a9438e918503ee1db46f683051cf100060038ea3011e38940278ea10a62123c07b80d500f212fc38a87130e3219b4352809503ea0234000803b006200847398c0d04fa3a4c1808090812b0254694808f1c4a004405d8199033a09ba04ac04f1d42001c751808f1c4a14c424780f701aa00e40d2877d0119023e00180bf017602f47a180f9199a3a4c10d80950cde02ec05e80bf1e8633340798c0d006203540474095817602f405f8f43199a03cc1ea8c0c8023001c001860b0a0600440cc80030176443a008c011199a025471280f91d2603cc60680f707de1d5204ac0071d46071c0278ea10a6203540f880071d46013c7508531091e03dc06a86a68023013c75080071d46123c00180f701d603bc0768c0d1d26389402b801106de3a641ec81f501e21a7a008c04f1d42001c75180ed1c4a14c407580d51b421ce435186630741001e00180f7009e3a8405b8e2502a2001c74d80f5181a0f9c01b865f0cc21a5c33680951bda00443e78e1b199a03bc7cb8e9309e60f640c18e990212045a008cf970022333405b80071d3603d405880f7009e30341f3865f0dde3a8427981b302373e3c74f4095800e3a6c07b804f016e03d460683e70cbe1bbc04a80031d4202ec08d81910f560fea008c0071d3603dc02780b701ea30341f3865f0dde025471280031d4202ec0ce80111bda3a7c08d819109e606ca07ac095016e389400180bb01d6333407a819d221e37b204ac199000e3a6c0278ea103ae30343dd80951999075e0cc80f5800e3a6c00180b71c4a054407b804f1d42035407a80eb1d2633343e786710cea1a9438e8e7f1d4e1d1c74c83d903dd) (ReplayFast.packedGroup 6 0x2e7c2fd832d0aae1084273860302e23ae2025c0570242012c53e8e910c5e258c3ae876722de1ccc37681e916160f7c11382ff173e474c2fd82a10aae10844e9404b840645bc025405780ae29f45588fbf188e1d744b18e770f4d015e5ea8e910c5e089c4b187670dda04e4585404f96fe219c585404b92c6311c558403b80760cf4259842108fe12d42398ed6808316bc630403d891e0b6c0748286807716bc52987290ba100e632385430aca332c1238019026205b201bc00f13dd00ce4b489b7076a25e2013c0270fee28945078cc70063135c17a8bbf17a236a2013ce81141d00866e5807106fd005648c843f121d0046303855d09cd002e6fc8471027e0d441c88404800b0eac04f83711b6d000e3098c070ae900060008003088e1064005801109cd000e0058e9b000a303400080031d3e12842568ea11d46115c755803b05d6197c28984ae801702440004005800a05bc7124001800a38940b180051c4a05bc6d08e9d00063a7c0088d29181a00cc0058001002a214a000c00b004200446948c0d1b4204040018e9f1d3a102c2498c571d4a000475185bb17461a32000c0111a5204040028e2500063a7c03f8001217211f48668031199a035c37c87c7039e37b474c81a907ca220a005c021181a368474e80051c4a13ac75181db0016367462b400b802234a401980031d3e3a74205849300160afc750400b9d3a001471280031d3e3e24279847d0ed2002c6664021802234a460680331b4204040018e9f1d3a124c0028e251d361d2c05b8ea300423a847c484f30ed21c2c331806e8043000c74f8eab0762197a00ac6fb0dfe160c33485251b290016002805900ae36840b28c0c800b001400a8ea10a62039c0018e9f092a071c03f80111a5200840d38fea8043005401c8ccd00423a6c0028ea10a62039c0018e9f092a071c0138da1006e00f453b8ea705ba0b8c7498e8f0082022c2e6819909862ffc0f8403d802a3a7401e816518ad00f60018e9f0816198c80a80151d42039c0088d29088201946b98c0c806f005401c8ccd00423a6c0258081000a3a8429880e7038e14440018e9f002234a400086a30e2e07c40fb8f850332066c18280a11bda3a4c15e82c5022a2e9c41f91f30a01009e00a80051d4214c407381c7002234a40138e93007a17340208ea7006e1a3c35183e0806f0044694810100423a6c01b800480830b5400a8039199a000417482e31d323a3c15e83e3065500f60088d290202008474d8015000a3a8429880e700063a7c24a81c709861c5c38c868f0d4a05342dd81f706be3a741eb83b722460f4c74c4027802234a408080211d36001400a8ea10a62039c0018e9f092a071c03f84ed1d4e009c26187170d1e00de2dd8a771d39009e0088d290202008474d8005002a3a8429880e7038e0c1475281f700da1a8c74e868f0b75008600a8003084211fa00ac0111a52008474d8041000a000c74f80151bda040c0cd84f9004e049a00ac01500063a7c0108e9b080e00446948041000a12540e3807f000200dc26584a11d3a017401e90190d1e1bcc213874b02ca013c04a403d81be039406c4037802234a401b81dd1b4204043398ccd007a037c0728c0d1d2617a418f81ad008500f60088d29020200540018e9f000a12540e3807f0df213ac01e4037804200440cf4027902a0fc200ac015181a00dc00080651d3a3de416a84a1004e034c0348ded03be3a6416d82e91d2621dc7534069802a303400281651b42029c0018e9f00423a6c20380111a52066c0a7870d0d2101960278004802b019c0108003002a1d2c75284a1089a15fc1ff40158042004474d8005002a00f674e8d311ef100560088d290082029c035865f05aa000c74f8495223200542b48da1007a3a4c03285e10949019675385b11d4a00c41814037814e004469480211d3601040018e9f006e36840328c0d00d23a743a580b080d30b5400084a11ef2113401390ed1d4a3a642bf82e91d4d019601b8da101aa00f600082db05ae0b7474c8e8f1d4e021481a403780063a7c0108e9b080e00446948005092a20ec346870900060b22018c5e70bb600da010c03102ca00846f6803d09e6065a01ec2511d3a059460680111a52000c74f80690cbe1bbc3b44021981a004469480031d3e33fc002cea300063a7c03f80111a52001474e805d0926102c010803d1d4200e462b80e708a2333407e8e9b1d4a0a2c14281651d2639cc6d0803f0202019474c84391d4e0b742e78df50ef2193c311843f09d20cdc108873d0b7d019607380031d3e01fc03284b9011b1dac62a86c2807b008475180031d3e001474e840b0926017403f80010946132c01e874b01fa3a942f385db1d263a9c07282dd1746415a01ecea300063a7c0028e9d0816124c0088d2908fa3334161879280433a8c0088d29004200f4606803301be01ac330866d011e11f4046408f802234a4751803d181a00cc06f806b0cd21c7432f86970d16000c74f80051d3a124c02e807f1d4200e466680bd1b4204040e1814d0e5e023c0f081e71bda3a641de90b6817b3a8c0108039199a012c0408ea105d6001474e80031d3e124c20580111a5200f4606803301be01ac32f86f50886187c334871d00ba01fc00081e5011e07040a881c51bda3a6408a91770d520dcc75384130ad600bc1058641020a041c2ff84d2811f)))) (q (q (q (ReplayFast.packedGroup 6 0x4c11c822722d615543cf85370c4a183408d8dff19ce06ac499411b8c4a044420e802e822f154403d807900fa1eb439387a909e20e041aa8013043233646f991e503561d3208ac75d08621b6c007810d8ef61fc2058c0b1012a18ac30a883681631d7436d800f016103f67de904e81631f6c39388188133003c0584095813202543d14099905e0264420800f0ff604343e8807b00fa1c9c07e8b910db6048411386e91615043604c884100f601e403e800f0ff620bc3938b910dbe089c11686c111260acc72f88a082131b84200409990fe0264284886a81fb454c39340fb8a1a1e2a04cc0991126003c3fd80950f460e9403c807d105e1c9c36f86c10d8a1f4403b84d700da0bd413f839d089d02664528431102e0de441740958a1a21fa024cd7f0756026402481ca804703f4153804501f6042442e8e91012a008c210850900da2822011c0451d220a9c0118a210a12282426b8bd10c5e1d7439985530a6e335445b410981f6011407e8e91026e04e47bf806913c627f44f8862b0ec619646378a250a2e2884011843f0842133c8b48a0881f703f407d8e91001e233a07ec00f1f7e1d7439980fd020b135c16f806c81fb311c60d810501fa07fc62382a710ba02541d28fbf0eb63da43b186590a120f4466a9145004e17ac5018625049a133464e89f3024a1c7c2d684350ac50416880803081fb03f40828c47001e02bc3ee85090062276a082c00f188e03f403485090eae1f6401889cc81fb03ec623800f117e01a43ab88bc81a303441dc40fb9d22143407640ef81de01a205ec0bd13dd03e618d867e810f021c19440f785b230aa07ac00f13f103ce312834e81e3003c05f40efa08a012a076c00f00d103ae26b829322d1038e81f804a81bf1f0437487491a5d0376284804a81b711cc003914e81b30efc67740d789be056206ac3410255031e538826c817f009c51140098b8e002205ec057086200f205bcac706122622059cf11069a04848af408fa07e3834113853722a9018e5878b1f1522243c56381ed095500f602b803d08660c0a01ec057011e29345258647100a200446a8063007a089c3718a46811f29342cc85950606292c5238fbf113a1d8c32c808e807b3efc3b186590b5e0f3c44e804118b6143401e408f98b614b45214063885a018c5204057951602cc58c805715860ed458b86110c5635145d9865715fe089c14d82ff0552242c403898280af015c05b863d16322c5c308862b1a8a023c3ae82270db61e54191405782fe02dc42680571f7102de7c58b1906060bac30d8b170c561d6c7b48b091632314c6838b128167003c4f5408f875e2c641df8a45070e3b7a034ca11015e022c507806b0e86374c1c98a0b00b60614034408b815e284403781ff14161504761806a80df28442e680af00d6023c506854714260954505808b00de2312047c0af00d615a4309808e815f284c2c38a11015e28342a38fd1079e3efc28885ad0eba0a042d386db13fe012c14d84f5073502c60578a0d1422151c2e0881313fe369c14d806b009627745098587064a3efc462875d02f61b6c1cd40af80d602bc2b48a1119be1d9c376875b1ed2284c4ee82a70fd21fb42c383cf1f9a16dc2dc804b1b0a0e5482740af8ad2284466f875b1ed2284c2c38b82814f10fc734406b80d62842050c62b0eba1d8c35f865901233d6414f8d0280d701ac50686131426024450780a10c5601043b180af0cb2025462d8a0b096610b43f7880f22aa091c11b8019026207ec2a240a18142282c048806b070a306a050c06b01422832048c06b141a02442198a0b0143008c210806d18350256035806903fd0246509806b141a184c3f7862b0eb63eac4f4803113fe35744fa406b9d1a282c0228e8d14160be4035408f80960f5c315875b1ed21d8c32c8a0f054e1fa43f68a0d14262e6c5c185af03a60f047098e2b18b5022e2858bbf13fd01a65068cdf0ec61964034842101162314285871113fd022e602822700d21084045809f16fe30a4507408b8fde01ac02bc63d00ad01be037851700d501be7df875b1ed20e943f782f90a8e01bc4ff828d13ea318c2d680b31afe0512037ca1100de283a038c4731c1637746ac406f854e012c1eb87e90fda284c03788a7141901be7df87630cb20f0a035ca110aa201ac0378a0d0a8e2efc509406f941601ac034842100db135c8b491d70e2206ac3f9406b9422283c0358a0d142632b444e406b93fe1fbc312854714263efc3ad8c1b1ed23354126860b13ea318c2d685a70efe051a034c0231421015e1c383270409012e557803b001e273c0258c011459012e218803b8076003c55489cf155e012c317875d1dae1ccc36683490bf6154c21087108077003c55489cf155e012c54b86150c521d743e0896300ae29f4558803b114e3b5a01dcab107462aa454b8a89155600ec8a28aac80af2aa4557800f139e012c475812100ae10842858a7e80af2a24554800f139e2abc022804b00ae23ac0908a970c2a18a43ae87c112c634c41af882700ca2aac2a38483028a0074217809d0402065465440658c2a18a43b1873b0e061d743998539087e15cc7ab855718ea358422d405782422a5c30a86290eba1d9c37687630e761ccc698882703d20f7c89c82ff075e015c113838b00b210bc6b58bef155610fc0b78ebb18e901666a484e680af) (ReplayFast.packedGroup 6 0x10c42198303001e15047698551007a04fc031875d0d9a4554113823717ce3c4404585091d1a0d9c4f34063806e15440078f65007900de01b8a9100c62c7a05bd155085a091c11b84a70a89018e7e0890f0686018c0a38ac706060ed40fc8989016e413c37586e7044e08b405e8f6900ae3acc062414785e22a4406589ef1daa051c587843114962c7c28482e51609051e4c48331161e214402b817f110e06042848b0509ae2f442a582f5071d018e01b80631312051c02b822d163e0bc4548903f0d963da45878dd3158e1d3c175414781920bc2031cc71158e2a4458f82eb001e018c17989ee827f091c11e410f8d06012a07acef71096120470340e9910a01dc6628cdc81c73d8c0f28588818b1b8c0c040c181820314294407180e2078478a40c781c601a201ec03d137901fe063807f1669031e0c0862f0eba1b3400789f901ea031c18f810f01d21e0a087cc83122d031e59c8b2d001e27e40638acf03021c9411380f5062e143417f8783122d04365dd8781093a0eec19786ed0da6196c1ed83dd17ce3e7407281c7021d03d603f8b35132206040078e9113f101fe0c0807f01e9031e5968181021a2cd409f8a51018e211c07a413f821a2cd40c0807f13f2143442e8916821b060407a802313220e8c18d8b3d153618bc3ae86db004626445d78d450242089c165878305360b4c48b913102ee05ec0758b2281d3089c074407f8c5e1d74366807f01d340fc54d40038b5e14e41af862f000622740208c05079e1d8c33c873b0cb21abc42a8c5b091a03a4086412b96ce008c4d4408d92be003c54880571526311c4e5400d801a0232091c00d0f1102d600680b482170034085411b801a194208bc00d0c9d04560068e2a821f0034372410d801a20aa084c00d078903ee0068644819f003432040b1801a4062056c00d0c9102ae7878d9f1e31028e2178f10812b3a5c0c0409382121a0a03ec22d239e2f9a03dca0513363a445a8407997ce28aa032c0051f7a2c2a02ccb0716be01e403d8b5d00ca267c02c82f916b1019603d8b5d001e2824748843316a90166006807906be003c504862f0ec61cec3ae86cd10de016449283331b162ca45aa843f115e019463a82e7084a108c10a86b280b301ec5ae831f00f20e2c1af800f141203245aa80650842024c09c8df922de12d48e9849f1ea6016203dc00d00f20e2c1af800f141218bc3b186590eba1b34399886f00f615a41318001042a0964356853f16aa1f040328a630e4a267c21084250c8a089c1998b7f124901ee5ac8b4d001e282431787670dda1d8c32c807b15be21bc0cc807d133e08ec5aa88a3154d01f6006807c80f3003c5048a5f00f22f745aa807f844e3bca03ec30918de3d845f88ba1058e039c25b8f6a80f7003c504862f0eba1b34497820300f601f45539045024210c45aa822d22de267a03ec62f0eba1b34497807b044e07fc6ed8b5480f7003c504903f154d01e60228b5e80cb00344378a5f16be2ca463e80651ece2d643ae87630e6619647b7855314c608ac11782f90716098c2fd8b5d01e600047e485ad04b2174435686b109721914091850e80ef221435a82ad1cf501c62518474808f04840024029832603340678dd8801b025410980290db6003403d807d001e1f5c8b387fc80531b6c35f807900fa0d0c39380470f5a1b14086854100524552023c3430db6011c11380711de60432038c0950e6601dc022848300e2108421784291e222ba4918879e80e31b6c393881d0e4601ec03f806d103e13ec41840478db602541a186cd069a0d1c09085fb0bee09dc7b8810c802711b40bc85a4801b00343178094801b02c43ae86db001a004c023800f0db631c408686db012a07fc0118116808f20b439380f08027004c416863d1f2a1712014c7ad0d7e01e403e8f728027003c3ae86db0e4e10cc05f400d816200343ae809503fe1b6c0098811112e20a403d807d2259004e009875d0db600a4007807b00fa1f543fe912d0fad00a63ae86db0e4e012c11d80fa802702540ff80130f8615048aa80290f6a14243de40298a82156c14482f72339004e014800f002500a63ae86bf00fa01e415a82270db61c9c04a81ff1de620a2009c09503fe1d7435f807900fa1fc47b98ef2801b025408a80230eba02c408a86db022e00343ae80950e461b6c03b807b00fe004c3938831103a13ec018881e80271d74399811500261d6c7b487630cb21c8c03d807f0ffa1f8c03484fb1a0e1f94038879e801b02c41c380b10eba1b6c08a811700520d7c051800d015602b403c80472222043c64b814d0d261b2418d830d19b9043e18d804700fe1e440c9812b027e046c2e7810f1dc104fe23e91688257063c0c984df221e173403f807d02563b347908f230af2167c2c8412b821e064a08dc07f1e3a043e23d9168808f01ec03f807900fa37fc6f98ca50b42051a014c75d022a00a40268047171500a63998013023600a41c38077025616841d1807b00f204fc0878ca5057a0b043c8887d05420bb209fc07700f601e4017813f194a051e70282bd08f237dc2e78e00827f30d44bf412b80f601e403e8cd91be6479418d879080530484366807b00f201f40148389054633646f980ef08f21edc7108c2e823701ec03f807900fa0e246ff8ce71d9a0af43c8914a802701dc03d807f00f213c41c0833906aa)) (q (ReplayFast.packedGroup 6 0x29645ee8a0080a3003c002800b00a2276c044822708622f7451b4051811e376c00580790c5e1d74366800f140a150409f8ed300a101e60448227001601e402c86110142002c047823b1a8a2582044cddb011d01e6047823b001e250c317875d0ec61afc32c804d0121001602c800f006e01e45008aa10112002c0478fbf175e35143ae8121044e1b6c002408999aa01e401b808f074a45145a88b45001e28045508865001601647df8baf0ec61d6c09086591ed217ac5a7836d14b20e1c03ec009074a098c12683f90d0a35547d381b7078e428203cc00b004601e44cb81ff0c5e1d8c32c838700b2023c6e9899b002e346429a40799daa023a01bc431001e01e44df800b011e032401b407988620164005808f1f7e1d74366804d00f101461138237016501361138dda806f003c5028059139a21ec7468a028017023c0058b5b006e03245a94037954a023c01b8a5d009a2b74028899d05f60452028caa5009a2b7401b8a5d00162d6c0288f5f0536369c0c08539001e01f450340518dba3ea45f48114809b002c5ad8dd3011d00de0058b5b011e374c552805915ba0ed40478037133a07e408a403796960454552805915ba0ed40058b5b066208b4367903f0a5e1b2c7b482f90acd002e047800b16a600dc2a0801310da15842a085cd007b202423880b6806f002c2168b5280172a9402686db0d9a1ccc005899d001e1f04503400b80160454113833100a1002e047809f075621b400585550ab2281c29b8421069600f401b4051811e027c02c8db717160a6c6a98adc8017027c1d585550ab214dc210803d0016274a026c74900b2023c02880891bf22dfc25a84b30ba216b404a8d7f0542274c0268131010d022655287730e9201644ce800f140e08b4044903f0da21cdc04a85550ba217d409286368113281c4ce829b0efe2a941168059011e2edc81f8b9115ba1b443658177074a1b0481386c505623974341808905fe29741d781bb070e0572028caa5084201444ce8f9b02290146061829b0e92043c5528059011e35642d182a301b216bc0c080510f06003c503831b00762b72028c08f1ab211c404f83ab08420164436822700a238a42ac8731204e044452e8335077e1a0c1cf8a0702ee04bc0dd41118c4a2ba4088811d0375036602c8773164e186c12e40c38842030c1138aa5001e1cd450340c3954a1dcc3a48059011e36dc4ce80950186036468185d308f6297456e82ff070e03a2061c7730e92016404a85ab0ba2340c2a38add01862e6c092c52d169504560078a06821f108402c84b308ee174419085ad07fe060204ac5ad0b5e025201dc03b062503b63b386ed0eba1b6c6c2904f1e82354a053c1810b36029a047c08f11f201640768b4b1236003c034862f15fe012a076ced918461434317875b1ed2244c3a78058811f308c31780590eba1d6c30886cd028e043c0768997188e2d1421685fd011e012a076c14701d9043e09282a7028e308c31787630cb2016400783d700d2217c0a18b49021e074c31a804b0782174408a85d2821f18bc3ad8f690eba1b6c02c8bf7170616b45a38e970536043a0a1c14710c6050c611862f0eb63da402c83cb075e0f241e38bf70b5a078a092cc2300b2050c7e883af0796051c5a48c2300b204942d6889d028e308c317875d0db61b3400780691236012c0778b470662068c4808e96828f052c1d18147029a451420b414d8296308c31787650e5a01647e88125075e16b41fe81470469052e0a68c23001e053c0d78c23029601620a7c943004628020a6c4310285052e6238242828f051c0a18c230c5e1d6c7b487630cb2016476c8baf1a8a0484113850d0bd61e3c489843d1a62247c629891d0a8e16b47488e97035e0a8c5c5809d0289050e0a18b4b1246050e0a1800f0296300460d414b91ae143452b4147801e306a0a1c05b1a4a2d1204cc35f00b6026460888fc820b003c50d4099820a0d7c395861700b618ac3ae86db013224d44838ab6820b0d7c04c800f00b6286a04cc35f00b6185c04c800f0c561d6c3b38f69021a231c2858153140102661af805b0776185c3158fd10eb61d9c7b486ed0132304c28a81531239026630b862b0ece1bb41dd8ba9124e438404c81a70e55026604c8b6281f3142453040bd8c220f3c5d78d450cae16d401f82a9046101965b080231345018e317870508b9015e16e8c2a807b0a846cd82ce8077048403240378242274a00bc037007a015c0318303001e02f43928227002e18fc181800f017a015c011862f0ece1bb43b186590eba1b343998cd30c6603e401d803107560daa01dc75b1ed200ea07cc0571592262c588804f1469005e02b8303001e18bc3ae80bd0e4a089c01186db0d9a005c4c58a93162241142868121000a244200bc0570606003c05e8725044e0c0c00b80570006008c31787630cb21d7439981051602098c004836b07460c6c07c836310fa1e447a28160817b1f844f8808b1182142401889e6811b22b40f480bc80c700f40468063028600dc317875b1ed2003c460803b85d600ec47389090e9e23d201dc50d00762bfc5604143811a0d6a031c63d1f2a00dc01e80630fea023601b803d00c6374c01b80570a2e0234089c3ab013e03166da8113062a050a046c00f00ae00dc3d8894113162614046896d0c22048a05ec3b50295018e0118056807b) (ReplayFast.packedGroup 6 0x8ac044824f0efe09841318c8b135e14dc3048601015215dc70685ad0b72041c20685a90772033c05684730d861aec002830f053a14545ca8ec71da20ebc0714089807e0d7c000835722621a0c0bb8103075e046c6aa853b0fe6383426a800480c71404002405b80c601440ff80230c5e1d6c3ae808900b60254308808b011e012a045c3870db61b34399835f207e4114045822f011e268c131800106ae44c434181030235025604789a88113014401181ff0006228c4b5405b8c5e1d8c32c85d10b5a008c2eb82dd0aa2025403289b30f921434044805a812b01440ff8387004618bc3b1870306be0f5c31282630a8e00042c9825b086a005c35786c7061a038422e406380a207fc1c3800f004618bc3b1865906be0f5c4a68003128e189413180010a8e02542e885d70b5a16d42c9825b086a1abc00b86c7061a03840314095801e01ac047c4b9002d0236642889102ee144427a805987e60012028c023001e01444ae893f008a18bc3ae87330d9a411409089730a12228c00289770c4a0162045c53b0812383202cc4d7220245a4698852b084235ac02c855280a301443d7804b12d6143428488ab00620012028c0450c5e1d743668733001e01444d487d3129a142428690451146001445c81211366135c698916917a2095c6b240518c5e1d74366800f0eae02bc3dc8051018d0226018800a80f701ec243407f899201d4592407b80862c9202dc05b117222cc00188b480f30cec0024051845602ca027cc270f0a2ddc59b8ab50c3601e4573800f14320ed419880510c761dcc3bb86db0dda0e641ee81e9009d01460078a19066201e457383b50a22014436d836507310146288807915ce0ed40078a190dd20f740f483770afa04848b483f3227a11ec0284079801e2ddc76a807914d60e2409a8a19156a2d9444a8473071a0bd41c785ab043e0a6c59b844f0492024a03cc2e51569016629b8a8680a32ad40bb83e9037a2b9c1d483ab143226ac0288b7506122ddc07e8c8480a306f41d583e90752368c5bb89ab14322b9c26b84e708422ad40bb84f3111e2e346428ec10dba1b8436d87010eee1ba41ed82ff06020c1c687818117be469c2db863b0b5a14bc0e380b50be212cc7ab8016809f2ad43669045024205dc07581b48023003c4ec8ad315aa00445688051009d0046569803500b22b3400888f70006142c03f88a70009014602c8acd15a600d4028853905f201fa028c1211a622b4c18c800f13b200d4317875d00b22b343e0896f0db620e402883450ea60e2c266852b1596120c0178a7902aa361c0bb8e1f22620ebc14d8dcb0512002a028cad3001e2764317875d0d9a014202cc8390b15004641c805900222b3202ccad315aa01643ae86db0d9a003c4ec8c4712de011c53c4011827234c47798011016d01663178ad280a340fc53c404f975e29e2024c50900d100f6090850901dd00d601a803b9da6162a01bc4f7094231b2009c42d1da6203c009803c806b011401a80371476185c570862d0eb6002c1358a3a806f003c024803b1436185c01b8bdd0e561d743ad8767007e1b6c36a86ed01ea2ada01dc049006a003c02780370eb61d9c7b486d50075013e1dd80af0ebe27da024c00f009229b44ac89c3179628ba024c035001e012404c88db138629b42d98a2e8093003c1d580370eba1b3436d8049138629b40468a2e809329541d5800f0c561d743ad87671ed21bb4027913b03d20f6c17f80510092286c0d88ab680933eec1e785110a3a16b4024800480a327dc0d88a98809f00d44a8403b8e562f7401f832f0c2e0da43768bc91a7e0eec7e88d81021a34cc7ce849d05ba071c2b6825301ca02c4085851e806f3efc7a4403583fe00d401b89350a1a2d9a01bca5503fe00d401b803b0c5a1d6c3ef8b20807707fc605403783fe090c01ac03703fe0f5c0cc83a5040604e40db9177072600d40028e110a4200ec6dd8e4b17ba1cac01f8101024e3f8c3508509014900ee0ff80f8806b0e4c5818139040645a423d913d006a3e8c1fb403783fe032c4e18617002e00dc50b86290ec6196450d808b097233dc2e88a150b5a382c60e4037819607fc0348dd31655002e284800580b200ec005808f000a032402840058016011401b804f000a002c03c802312e101e601d800b011e00dc28b804f0c2201e43d989611332048c09b894280f3002c0118037806e002c028c62f0eba1b3401d85cd000a2b640078aa1140240fc19880ec809f023c089803a808f40fc8228227008d00ee005800f00a2013c03d800f009e28140028adb0016023c317875d15461b341988347044e00ea027c08f000a002c05080891d22013c4b880591f7e1d7436d807914f6011c5d7404f801602840448e9100b20254115804f0f662584059cfbf0ece1bb43ad8f690eba1b6c6428bb3115a22448278397039a0b8c072849d0d71013e050800b00b202247df87670dda1d8c32c875d0d9a1ccc03c804f011d022602c80b3001e00144ed800b0112023a059c005001e276c0058fbf0ece1bb44a18309209e2732050c05900a2003c500800515b2002c55083b5017a2eca03cc22700f2025600580510e4a18bc3ae86cd207e2a8203cc2270016014400780051402276c3f38c051406151c03c862f0ec60254119823f023e051204ac65914020d644a14089864a273203cc00b008a))) (q (q (ReplayFast.packedGroup 6 0x89415d8632801b00d47788019085e10a400684e115d100360068040808b00d400b838b083611f417e4041803a18fa006c019085e362c27084e5006a3bc42148421002618c443e862f0ec61c0c00b801d0006173418f82d3059611ec23e838b0062019c0b7816508b6117c02e89150082393424685ef1dce35440cd82f7001a380c5e28f06808300d42ec82791c1e1692018c38b00260074147825f027600ba00cc6311de2362c01a80170006120c01885ed0082177c00c806d004e1484708816b219a04a2020cd8b1de200c42f6859b004d00c601a801d05f218fa013c035002e0e2c14180ab02d605942738019004b097c3424013804e10a400980350006009430186050c02189427e844f0a423844018859b07163caa018c031075618c4001844f002638442908035002e0e2c79580450ca601040b78e4a808b11dc8b24041806a0e2c7958f170272353c7748017003a194c7928db100de0a14145827900ea0594073820b044a3a142f885811dca00046dd803f0b4206fc16c81010d023c7a018c003089e004c7088521006a005c00e86330c7e0e2c09c8f2b18a2178c2d2865308f633ca012c02709c2009c2148013006a009415383ab013e36e412681130b360e2c0dc82fc804b00d410e8027085210bc009800f11b200940188d6b049a0bd430680050a6e010407f80130c5e1d9c37687630cb21d74366875b002e00740078003008a14240638ae100d221cc5b1804b01de2d8401f822917423d8463583310c2612dc25e83b30c9a135408b40458026000c09e4041804e004c00e8003008a01044ba4045806a009c217800f0026087446c802500620bd40028003008226844d68c8712c901062178035043a10a4007801311b2009412680311ad61834022835305ea04c400b80030082011c0c380511c220e2c0aa8e0f1e5609e432940518a4e40cc0684047802600d400185211c220e2c06a8fa1035a33aa022c42f001e004c46c8025006a10bc2148d6b00890106217800f002623640128035085235ac00e847708fa132402080458efe3e9484640418b52161402f849900c10096009862f0ec6196400e8003010a0094040883d0f8a422c5eb84b300be3d8403085db111900c610e838e804f32cc26b80050026000c00e862f0eb63da43ae86db004e14240258ae1011a2d9a014c4d70009009e009862f0eb63da400e800f0006277c4fb8a1b11322742009ce8d0192004a011c003001e2acc8e88026803b003c001801d006a18bc1c3875d0d9a1b6c0118029074a00f48a28045018e01ac02580ef16c62684095812119aa00c403e800500ca227402084f5008d011601a8029074a451400e80230a1201140024047855244c2022c4d719aa0bd45e8824d04d100f62188034805300d401e800509ae00a431e8327229e1e4435e403d87ae1052014c01d004600d426b8c3500da453c239842f15d209147c080548047440400291bd22020014007862f0eba1b341d2803d2391007601a8ed50906008c02282270c5e1d7436d86cd070e0e8c8a2828300520074025402388620c6c007800313ee04140118068808b10c4317875d0d9a0c6c0078003018e007481f89f7020a008e3af83af1c722caa00ec4310636000c54c8ab70ebe0ebc71c8cd08007000c767801d0006011c022802300a618bc3ae86cd0e66120c1418051024204b41a485fb065a16740178da91e223e340c4405185060e2c241835f0aa234c4669802f1e22006407f81551b0e2ba4210859b0bda3adc18e8f191b7a08bc11588831c9a1d6402e86730ea233b4346847b01f6102c7904029a08a04840288ee92202181c01440519a6200bc6b58f1102aa361c0148ae902ee01e466b8e1e805334c42958cd315d200bc0aa8d8702ee064c89881df0536372c01440478046014c00e80030c5e1d9c376875d0db61b341d5809f008e36dc16884f7054601445408b0b026205042c784e50706021c20f802e80b7112c7c78e748043026c238802118f2027423d801880a70114011801d000618bc3b187030eba1b6c1c5831f01361e0c17c84830b9a0a9c2f6805b00de014c788808918f239840c440899e2234c401781551b0e05d45e681d501b6064a037c38b04f201cc03a816b02ca383c7888d3102920dd202dc38b002e0d7c14c82911d0e3b9c78c806700e605ac0b78261045601747888d3100323934017842101ca361c22f900702ee2f14246913102123c1a010c2d30c62119a00ec0230746451401183a306360b2c150804510fa0e1c8e180170c5e1d74399835f0aa21e44069848908da00242cd82991e42298c232816b02de05943858d511c9a3bf46de40038006003c02280230906016c044806f00420074125402188e63e4c26e87f30a02113c8888fb50c020082037c003001e01ba044c62f0eb63da404180850ffe1f643ee879d113d01e6300859080df001428480ae80b7008c0018051022603c2028c5cd0622008a001c0231daa0114007802300a2009c0378387185a000c02d83af1192098c2a38d55177a002a02dc62f0eb63da41e78fcd172a16b403c405187460c6c77783870c7a1dd41e483c717b2081c2c28216804701440ff805b0c7a008c7ba83270f221af46c181ae80b7008c028805b136a18443e587cd001e02fc0ff83870c5e1d8c39d875d0db61b343ad83d7134a259c4a4903f007e) (ReplayFast.packedGroup 6 0x1704021877f01e500fe30d863b0a22147402c403d8056000c01d8199006600f400e800d006a010402e84ab031a1d3c04981eb01ca1dcc36686db207e411470f803f0206049c04086871c3900ee007805500d200c6284807300e201da015c08300d6021c04180210076003c024802b0a1200c4277850b0ee6011436d90371cba05dc14d86d923a60fd47bb402b80761e1c0438083004200ac2848031008213bc03e8773074a1b6c81b8e5d02ee0a6c7468fa7000211642fc81fd19f1021e06e8083805601c6004800680af00a46b280830182016201dc3870056098c0438cd30c4a151c00487450232001c2e4815700e2034c7d380028057021c0154007805200140038062805700ac2258077072600ec2cd8f1900e6015c030808f0b36000403b808b151a1e5c7c080891e9a108403a807306420182045c59b00ee018c0108f4f00ea01cc7cf806080c7001403140138b5a16bc009407d8a160112021c027008601f427740379f1e00dc23f4089800a11fa043cdd30005021630d851d186213ea035c509003d0086035801f0a260082031c02900c5005e21b8016810310ec00b407f88a2005a03dc425002d01ce21f801680e313cc36b400588e60012033c46f000900ae2a684d8802b114413a401387fe01da001c00300ce10b413d4003800201c40098003001e01cc0338c3522020e2c03f80770ee2112c116802b010231c403d859b002a3c62040c06709ae453c3f9844f1f6a44446e5401380ce0b940094003800600c203dc5ed0aa2166c03b801700ce135c2868057087e3c6423983ed02e235a40d3807a80071434001407f8716098c312881b040101f602885190021004e00f850d0025013e0c5800480030004027407b8002029a03cc0011ae900ce0008032802b000400a40778002060203ac001082101ce00088cc80e30004478406f8002099a015c001005501b60008a7480d7000461240678002308a032c001108501860008b3e80bf000454e405780022cc202ac00113f5014e0008a8280a30004571404780022bb2022c0011259010e0008a3c808300044d3403d800225e201ac001136d00c60008a64804f0004577402580022df2011c001157500860008b42803f00045b7401d800225a200dc001146100660008a268027000449d400d8002264a005c0011295000e47080018032008472f80130042006401a800b003a003c1c5800100060a3c01882948007007c21784290002006c01a838b0c5e1d8c38180170006098c12f800d18f2186200fc013006a0e2c00080170032002c00e800f003e098c2f6807b004602aa00fc0130042000401a838b002e0064005828f052a165c2f385ed00f5000601a838b00e605ac0b2800109ce009479b400182ca004c01a838b00e605ac69880411ad60f34005804300ce006c000862f0ec61c0c00b801d0006108422d89150f7e17740138d77003d009e00580130086008401a801d04f20a2c1ba8bc701d1006e0b7801300420064005803507160074007802700360a3c018c5e51f89006e00c80270b2e004c01080350716002c00d842f181213dc214862f0ec61c0c00b801d001e000c12f826104e6003463c80a3005e00c46c380bb0992333c3db86670ca60eb4152819318a201dc1bd80b9135a18d426d40278026008401a838b0016006c2178c091b8e0bf43bf8dae8037008401a838b003205bc00d85ed04c6165c14a401b802600646f580350716005c005801d00fe01ec10484c702d203340ec84e68003004c01080350716005c00c800b1c9a385c2cb85ed1c8a009c03d84530bb6179c02182791c9e38dc65a801b0001009e0108e170026393400b80190b9a002c01e870f008609e41458026807b008470b8e4d003217342ed85e708fa393c71b80571969009e65a8e3701ee0002011c3ad21990086001803d044e002c009800f0c5e1d7436682430c96031c590860f0a1a38ec463401f8716354200cc01d0026002c00783ad2165002e009800b0482089c317875d0d9a003c0018019118e40fc4764019801e18bc3ae86cd0a1a031a005cd8b0c5e1d8c3818017000600640068283001500366f5885721161884444400b806a00642f682a7003e097c0058f37001a09c41398044801718bc3ae86cd0026003c0908c7901de30d4005400d806a007c6c580030716004c00c85ed002e00342cd875905323c640b78915034e3932006c03504be3c44698802f1b0e05546b58f3704c20e2c0068d8b06be004c153801d0006008472d81330be6220c03880d708fa384467d40219a6200d412f8f1104f200c426480970042333a00fc035071600640068d8b0c5e1d8c3818017003a007c6b5802305220a3c2cd806702d60594342837509ce108422f84b305de077c2418930804700d41c58013003217b40068d8b002e000c18f859b004e3c646e384e521fa24546bb8758803f00d41c580190bda362c00b8d31085205ac055828f063e166a00ccd8b006a18bc3ae86cd003a003c001826300820064196801f1ad634c41c5812102be05ac147834906ea0bfc5b989de803f00d400c83410c12182c3178d8b1dba010413186250ec6196400f842f013a14ac27b8485090e04842c984b3004616b42d085d505fe0b3200cc2830031010600180130f35006601a800d1dba098c312838b17f2206c669815f02ca0fac698828f028a)) (q (ReplayFast.packedGroup 4 0xb40338e8d0bda1342002c0050046000c0008035003203246ed8025044e40fc36886c10cb202440004005805600040018005001a0074019800b0c3614746ed863b0662089c62540058a12012c0018001000e013400240078002015428e80c916820c2405f4005876a000481f86eb11360324365830902ee3da401f80608003000c0028cd50022001c000844b006e0024891400780c6001c25880d08023001400880070b860342008c00519aa016c000c0010f2e008478b81990272359c0b9817102ce31747338cf51b9d001601583ab013e3ddc062863e8003000c01d800100260044179801f000a01d2008c02b002200c402840138026017c03980768027012c002c50900e100060008003007600ac01e822d000a014c011805f00e601dc410804b00f2344c00d8509005232cc5e8854b0852015c0178bd3009e361a002c005007a004c037802b004e00ec000822d207e1b4432c86c1004a0c2406f82b70bae005439a4013800a163403a40058076000401e822d207e1b3437486cb1ed21b4439b8005076a226c6808177007e01842c6916b00ed001601e803b000208b481f86cb1ed21b4432c87370056017400880730102005c03b873500fe01ec2aa853d0082011c2e885b50bae16b4009830b0e8a1184002806d02fa0212020c02b1b4e) (ReplayFast.packedGroup 1 0x31b160002001c00f005600140328001085a00e40014005800a00042168ed30006203c05b80011da610b4407802922be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28721 : (runProg 6 (evenMask 217) (s28721,get4 s28721 0) p28721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4321 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z795 76),Z5391,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1658,Z6795,Z1658,Z1658⟩,⟨(R u121 Z2955 121),(R Z7357 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4668 u112 112) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5518 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6892,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3390,(R Z7520 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),Z4988,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R Z5682 u100 100),Z1184,Z1184⟩,⟨(R (R Z2342 u110 110) u125 125),Z7045,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3654,(R Z7735 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z620,(R (R Z5251 u100 100) u112 112),Z620,Z620⟩,⟨Z1421,Z6714,Z1421,Z1421⟩,⟨Z2646,Z7181,Z2646,Z2646⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5411 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z6819 u28 28),Z1712,Z1712⟩,⟨(R u57 Z3033 57),(R Z7409 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R Z4723 u124 124),Z294,Z294⟩,⟨(R u117 Z1053 117),(R Z5560 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z6916,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3470,(R Z7592 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z440,Z5033,Z440,Z440⟩,⟨Z1222,(R Z5790 u107 107),Z1222,Z1222⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7081,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3722,(R (R Z7757 u28 28) u52 52),Z3722,Z3722⟩⟩,⟨⟨Z657,(R Z5292 u112 112),Z657,Z657⟩,⟨(R u126 Z1539 126),Z6734,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u117 Z2761 117),(R Z7217 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4463 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R Z5446 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,(R Z6845 u28 28),Z1787,Z1787⟩,⟨Z3317,(R Z7444 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z324 71),(R Z4940 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5591 u100 100) u112 112),Z1108,Z1108⟩,⟨(R Z2053 u38 38),(R Z6944 u52 52),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3531,Z7622,Z3531,Z3531⟩⟩,⟨⟨(R u106 Z484 106),(R Z5196 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1277 121),(R (R Z5815 u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7123,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3823,(R Z7806 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z707 7),(R Z5320 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1568,Z6753,Z1568,Z1568⟩,⟨(R u117 Z2852 117),Z7258,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4230⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4622 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z5488 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,Z6869,Z1871,Z1871⟩,⟨Z3352,(R Z7466 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R Z4964 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5632 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6989,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3596,(R Z7691 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z577 76),(R Z5227 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1355,(R Z5838 u112 112),Z1355,Z1355⟩,⟨(R (R Z2607 u118 118) u122 122),Z7151,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3861⟩,⟨⟨(R u71 Z746 71),Z5347,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,Z6776,Z1633,Z1633⟩,⟨Z2914,(R Z7297 u28 28),Z2914,Z2914⟩,(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4340,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u112 112),(R Z5396 u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1668 1),(R Z6804 u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2962 121),Z7377,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨(R u84 Z1014 84),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4995 u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5687 u100 100) u112 112),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7051 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z629,(R (R Z5256 u100 100) u124 124),Z629,Z629⟩,⟨(R u76 Z1426 76),Z6718,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2659,Z7189,Z2659,Z2659⟩,Z4061⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4399 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,(R (R Z5419 u93 93) u100 100),Z869,Z869⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6830,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7415,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4922,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5566 u93 93) u112 112),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6924,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3491,Z7602,Z3491,Z3491⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z5037 u112 112),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u84 Z1227 84),(R (R Z5795 u107 107) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7097 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3756,(R Z7762 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z681,(R (R Z5297 u112 112) u127 127),Z681,Z681⟩,⟨(R u126 Z1545 126),Z6740,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7225 u52 52),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4479 u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z5451 u100 100),Z907,Z907⟩,⟨(R Z1814 u100 100),Z6849,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3321,(R Z7448 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),Z4947,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R (R Z5597 u100 100) u127 127),Z1119,Z1119⟩,⟨(R u102 Z2072 102),(R Z6957 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3550,(R Z7641 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z509,Z5205,Z509,Z509⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5820 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R Z7130 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3827,(R Z7821 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z716 7),(R Z5327 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z6757,Z1585,Z1585⟩,⟨(R u117 Z2864 117),(R Z7270 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4236⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4642 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z998 84),Z5496,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1897 u53 53),(R Z6876 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3359,(R Z7472 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z344 7),(R Z4971 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5642 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z6996 u28 28),Z2204,Z2204⟩,⟨Z3615,Z7705,Z3615,Z3615⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5233 u93 93) u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1365 u28 28),(R (R Z5845 u112 112) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2613,(R Z7156 u52 52),Z2613,Z2613⟩,Z3866⟩,⟨⟨Z758,(R (R Z5356 u100 100) u112 112),Z758,Z758⟩,⟨Z1638,Z6782,Z1638,Z1638⟩,⟨Z2924,Z7301,Z2924,Z2924⟩,(R Z4285 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4347,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R (R Z5401 u112 112) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1692 65),Z6810,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3019 57),(R Z7395 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4686 u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1018 84),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1987 7),Z6902,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3427,Z7571,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5001 u100 100) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5692 u100 100) u112 112) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,Z7059,Z2401,Z2401⟩,⟨Z3670,(R Z7747 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z647,(R Z5280 u107 107),Z647,Z647⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6723,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2664,Z7196,Z2664,Z2664⟩,(R Z4093 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4419 u93 93) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R Z5429 u93 93) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1757 102),Z6836,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z3203 126),Z7422,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4930 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5571 u93 93) u112 112) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6934,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3503,Z7611,Z3503,Z3503⟩⟩,⟨⟨(R u106 Z473 106),Z5042,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1242 57),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2463,Z7102,Z2463,Z2463⟩,⟨Z3775,Z7779,Z3775,Z3775⟩⟩,⟨⟨Z692,(R Z5305 u124 124),Z692,Z692⟩,⟨Z1554,Z6745,Z1554,Z1554⟩,⟨Z2832,Z7241,Z2832,Z2832⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4508 u100 100) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R Z5476 u107 107),Z928,Z928⟩,⟨Z1819,(R Z6854 u52 52),Z1819,Z1819⟩,⟨Z3325,Z7454,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z332 71),(R Z4952 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5622 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2097 57),Z6964,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3568,(R Z7649 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z519,Z5209,Z519,Z519⟩,⟨Z1328,Z5825,Z1328,Z1328⟩,⟨Z2560,(R (R Z7135 u28 28) u52 52),Z2560,Z2560⟩,⟨Z3833,(R Z7832 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z723 7),(R Z5334 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6762 u52 52),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7276 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4648 u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),(R Z5502 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6884,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3376,(R Z7486 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4977 u93 93) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),(R Z7007 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3633,Z7711,Z3633,Z3633⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5239,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1384,(R Z5855 u124 124),Z1384,Z1384⟩,⟨Z2633,Z7162,Z2633,Z2633⟩,Z3881⟩,⟨⟨(R Z780 u12 12),(R (R Z5362 u100 100) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1642,Z6786,Z1642,Z1642⟩,⟨(R Z2928 u118 118),Z7325,(R Z2928 u118 118),(R Z2928 u118 118)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4371 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5406 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6815,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3029 57),Z7402,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R Z4702 u124 124),Z290,Z290⟩,⟨(R u84 Z1022 84),(R (R Z5553 u93 93) u107 107),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1995 7),Z6908,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3443,(R Z7588 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5027 u107 107) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R (R Z5697 u100 100) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2407,Z7075,Z2407,Z2407⟩,⟨Z3692,(R (R Z7752 u28 28) u52 52),Z3692,Z3692⟩⟩,⟨⟨Z652,Z5287,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6729 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u84 Z2705 84),Z7202,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4436 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z895,(R Z5436 u112 112),Z895,Z895⟩,⟨Z1768,(R Z6840 u28 28),Z1768,Z1768⟩,⟨(R (R Z3233 u61 61) u64 64),Z7436,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4936 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R (R Z5579 u93 93) u124 124),Z1103,Z1103⟩,⟨Z2047,Z6938,Z2047,Z2047⟩,⟨Z3519,(R Z7616 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5050 u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u121 Z1265 121),(R Z5808 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2509 57),(R Z7118 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3783,(R Z7794 u52 52),Z3783,Z3783⟩⟩,⟨⟨(R Z702 u110 110),(R Z5313 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1559,Z6749,Z1559,Z1559⟩,⟨Z2843,(R Z7252 u28 28),Z2843,Z2843⟩,(R Z4225 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),Z5482,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6861 u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3335,Z7460,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R Z4959 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6972 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3589,Z7672,Z3589,Z3589⟩⟩,⟨⟨Z531,Z5216,Z531,Z531⟩,⟨(R Z1338 u122 122),(R Z5831 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7145,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u71 Z739 71),(R Z5343 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z6769 u28 28),Z1614,Z1614⟩,⟨Z2909,(R Z7290 u52 52),Z2909,Z2909⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4655 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1006 84),(R (R Z5512 u93 93) u107 107),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1954 102),Z6888,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3384,(R Z7510 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z368 71),Z4983,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z7029 u52 52),Z2310,Z2310⟩,⟨Z3645,(R Z7716 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z602,(R Z5245 u124 124),Z602,Z602⟩,⟨Z1390,(R Z5866 u124 124),Z1390,Z1390⟩,⟨Z2640,(R Z7172 u52 52),Z2640,Z2640⟩,Z3915⟩,⟨⟨(R Z784 u12 12),(R Z5385 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1654,(R Z6791 u52 52),Z1654,Z1654⟩,⟨(R u57 Z2945 57),Z7345,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4306 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z796 76),Z5392,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,(R Z6796 u28 28),Z1659,Z1659⟩,⟨(R u121 Z2956 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4670 u112 112) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1011 84),(R (R Z5519 u93 93) u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6893,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3412,(R Z7526 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R Z4990 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R Z5684 u100 100),Z1186,Z1186⟩,⟨(R (R Z2344 u110 110) u125 125),Z7046,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3656,(R Z7736 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z621,(R Z5252 u100 100),Z621,Z621⟩,⟨(R u84 Z1422 84),Z6715,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2647,Z7182,Z2647,Z2647⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4393 u93 93) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5415 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,Z6821,Z1715,Z1715⟩,⟨(R u57 Z3034 57),Z7412,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4730 u124 124) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1056 117),(R Z5563 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z6917,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3471,(R Z7594 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z446,(R Z5034 u124 124),Z446,Z446⟩,⟨Z1223,(R Z5791 u107 107),Z1223,Z1223⟩,⟨(R (R Z2449 u107 107) u112 112),Z7088,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3735,(R Z7758 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u46 Z659 46),(R Z5293 u112 112),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1541 126),Z6735,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u117 Z2764 117),Z7219,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4464 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R Z5447 u100 100) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R (R Z6846 u28 28) u52 52),Z1788,Z1788⟩,⟨Z3318,(R Z7445 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),Z4944,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1110,(R Z5592 u100 100),Z1110,Z1110⟩,⟨(R Z2054 u38 38),Z6945,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3545,Z7624,Z3545,Z3545⟩⟩,⟨⟨(R u106 Z485 106),Z5200,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1288,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1288,Z1288⟩,⟨(R u121 Z2541 121),(R Z7126 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3824,Z7809,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z710 7),Z5321,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1569,(R Z6754 u28 28),Z1569,Z1569⟩,⟨(R u117 Z2854 117),Z7262,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4624 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z5491 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),(R Z6872 u52 52),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3353,Z7467,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),(R Z4965 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5636 u112 112) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6990 u52 52),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3611,(R Z7692 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5228 u93 93) u112 112),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1358,(R Z5840 u112 112),Z1358,Z1358⟩,⟨(R (R Z2608 u118 118) u122 122),Z7152,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3862⟩,⟨⟨(R u71 Z748 71),(R Z5351 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,Z6779,Z1634,Z1634⟩,⟨Z2921,Z7298,Z2921,Z2921⟩,(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4342 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R Z5397 u112 112),Z811,Z811⟩,⟨(R u1 Z1672 1),Z6807,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2963 121),Z7378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,Z4682,Z268,Z268⟩,⟨(R u84 Z1015 84),(R (R Z5526 u93 93) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1981 7),Z6898,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3422,Z7549,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z402 1),(R Z4996 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1198,(R (R Z5688 u100 100) u112 112),Z1198,Z1198⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7052,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3665,(R Z7743 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z632,(R (R Z5257 u100 100) u127 127),Z632,Z632⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6719,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4403 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z5423 u93 93),Z873,Z873⟩,⟨(R u102 Z1744 102),Z6831,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7416,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4923 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R (R Z5567 u93 93) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6925,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3498,Z7606,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z467 76),(R Z5039 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1232,(R (R Z5796 u107 107) u112 112),Z1232,Z1232⟩,⟨(R (R Z2453 u107 107) u127 127),Z7099,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3760,(R (R Z7766 u28 28) u52 52),Z3760,Z3760⟩⟩,⟨⟨Z683,(R Z5301 u124 124),Z683,Z683⟩,⟨(R u126 Z1546 126),Z6741,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7230,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4198 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4486 u100 100) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R (R Z5452 u100 100) u124 124),Z909,Z909⟩,⟨(R (R Z1815 u100 100) u107 107),Z6850,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3322,(R Z7450 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z329 71),Z4949,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u118 118),(R (R Z5618 u107 107) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6960,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3563,(R Z7645 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z512,(R Z5206 u124 124),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5821 u112 112) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2548 121),(R Z7131 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3828,Z7824,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5328 u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u93 93),Z6758,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2876 u127 127),Z7271,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4241⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4643 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z999 84),(R Z5497 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1899 102),(R Z6881 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3372,Z7474,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4972 u93 93) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5645 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z6998 u28 28),Z2207,Z2207⟩,⟨Z3616,Z7706,Z3616,Z3616⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5234 u93 93) u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1372,(R (R Z5846 u112 112) u127 127),Z1372,Z1372⟩,⟨Z2625,Z7157,Z2625,Z2625⟩,Z3868⟩,⟨⟨Z768,(R Z5357 u100 100),Z768,Z768⟩,⟨Z1639,(R Z6783 u28 28),Z1639,Z1639⟩,⟨(R Z2925 u118 118),Z7313,(R Z2925 u118 118),(R Z2925 u118 118)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4358,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z5402 u112 112) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3020 57),Z7398,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R Z4687 u124 124),Z287,Z287⟩,⟨(R u84 Z1019 84),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1990 7),Z6903,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R Z5021 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R Z5693 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2402,Z7071,Z2402,Z2402⟩,⟨Z3689,(R Z7748 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5283 u107 107) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6725,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2665,Z7197,Z2665,Z2665⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4422 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R (R Z5430 u93 93) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1758 106),(R Z6837 u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7424 u28 28),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4932,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5574 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,Z6935,Z2030,Z2030⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩,⟨⟨(R u106 Z476 106),(R Z5045 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1245 57),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2469 46),(R Z7105 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3776,(R Z7780 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z695,(R Z5306 u127 127),Z695,Z695⟩,⟨Z1556,(R Z6746 u52 52),Z1556,Z1556⟩,⟨Z2833,Z7243,Z2833,Z2833⟩,Z4221⟩⟩,⟨⟨⟨Z87,(R (R Z4510 u100 100) u127 127),Z87,Z87⟩,⟨Z932,(R (R Z5479 u107 107) u124 124),Z932,Z932⟩,⟨Z1822,Z6855,Z1822,Z1822⟩,⟨Z3326,Z7455,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),Z4953,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),(R (R Z5623 u107 107) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2099 57),Z6965,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3570,(R (R Z7650 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z520 76),(R Z5210 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1331,(R Z5826 u124 124),Z1331,Z1331⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7136 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3835,(R Z7835 u52 52),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z725 7),(R Z5335 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),Z6763,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7278,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4649 u112 112),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1003 84),(R Z5506 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6885,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4978 u93 93) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5674 u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7019,Z2295,Z2295⟩,⟨Z3635,Z7712,Z3635,Z3635⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5240 u112 112),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1386,(R Z5856 u127 127),Z1386,Z1386⟩,⟨(R Z2634 u52 52),(R Z7165 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3882⟩,⟨⟨(R Z781 u12 12),(R Z5382 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1646,Z6787,Z1646,Z1646⟩,⟨(R Z2930 u118 118),(R Z7333 u28 28),(R Z2930 u118 118),(R Z2930 u118 118)⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4375 u93 93) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5407 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z6816 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3030 57),Z7403,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4703 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1023,(R (R Z5554 u93 93) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6910,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3445,(R Z7589 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),(R Z5029 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),(R (R Z5705 u100 100) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2411,Z7076,Z2411,Z2411⟩,⟨Z3694,(R Z7753 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z653,Z5289,Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z6730,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7204,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4442 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5437,Z897,Z897⟩,⟨Z1770,(R Z6841 u28 28),Z1770,Z1770⟩,⟨(R (R Z3234 u61 61) u64 64),Z7437,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4937,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1104,Z1104⟩,⟨Z2048,Z6939,Z2048,Z2048⟩,⟨Z3521,Z7617,Z3521,Z3521⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5056 u124 124) u127 127),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u121 Z1270 121),(R (R Z5809 u107 107) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2515 57),Z7120,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3784,Z7795,Z3784,Z3784⟩⟩,⟨⟨(R Z703 u110 110),Z5314,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1560,Z6750,Z1560,Z1560⟩,⟨(R Z2848 u53 53),(R Z7254 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z5485,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6864,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3339,Z7461,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),Z4960,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5629,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6980 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3591,(R Z7685 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z545 u107 107),(R Z5221 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1339 u122 122),(R Z5835 u124 124),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2589,Z7146,Z2589,Z2589⟩,Z3858⟩,⟨⟨(R u71 Z740 71),Z5344,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6771,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2910,(R Z7292 u52 52),Z2910,Z2910⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4662 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5513 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1957 102),Z6889,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3385,(R Z7512 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z369 71),(R Z4984 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),(R Z7034 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3647,Z7718,Z3647,Z3647⟩⟩,⟨⟨Z609,(R Z5246 u127 127),Z609,Z609⟩,⟨Z1391,(R (R Z5868 u124 124) u127 127),Z1391,Z1391⟩,⟨Z2642,Z7173,Z2642,Z2642⟩,Z3923⟩,⟨⟨(R u76 Z785 76),(R (R Z5388 u107 107) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1655,Z6792,Z1655,Z1655⟩,⟨(R u57 Z2946 57),Z7346,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4307 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4323 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z5394,Z798,Z798⟩,⟨(R u1 Z1663 1),Z6797,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2957 121),(R Z7361 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4672 u112 112) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6894,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3413,(R Z7528 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4993 u100 100) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1191,(R (R Z5685 u100 100) u124 124),Z1191,Z1191⟩,⟨(R (R Z2345 u110 110) u125 125),Z7047,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3658,(R Z7738 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z625,(R Z5253 u100 100),Z625,Z625⟩,⟨(R u76 Z1423 76),Z6716,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2649,Z7183,Z2649,Z2649⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4395 u93 93) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R Z5416 u127 127),Z859,Z859⟩,⟨Z1728,Z6823,Z1728,Z1728⟩,⟨(R u121 Z3059 121),(R Z7413 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4731 u124 124) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u93 93),(R (R Z5564 u93 93) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2013 71),(R Z6922 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3472,(R (R Z7595 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z461 u12 12),(R Z5035 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),(R Z5793 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7090,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3746,(R Z7760 u28 28),Z3746,Z3746⟩⟩,⟨⟨Z663,(R Z5295 u112 112),Z663,Z663⟩,⟨(R u126 Z1542 126),Z6737,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7220,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4477 u100 100) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z5448 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,(R Z6847 u28 28),Z1791,Z1791⟩,⟨Z3319,(R Z7446 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R Z4945 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5595 u100 100),Z1114,Z1114⟩,⟨Z2055,(R Z6949 u28 28),Z2055,Z2055⟩,⟨Z3546,(R Z7630 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u106 Z486 106),(R Z5201 u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1296,(R Z5817 u112 112),Z1296,Z1296⟩,⟨(R u121 Z2542 121),Z7127,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3825,(R Z7810 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z713 7),Z5324,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,Z6755,Z1574,Z1574⟩,⟨(R u117 Z2855 117),Z7265,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4628,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R Z5492 u112 112) u124 124),Z969,Z969⟩,⟨(R (R Z1894 u38 38) u53 53),Z6873,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z342 7),(R Z4966 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R (R Z5637 u112 112) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6994 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3613,(R Z7694 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5229 u93 93),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1363 u28 28),(R (R Z5841 u112 112) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7153,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3863⟩,⟨⟨(R u71 Z749 71),(R (R Z5354 u100 100) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,Z6780,Z1635,Z1635⟩,⟨Z2922,Z7299,Z2922,Z2922⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4343 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5398 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R Z6808 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7380,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z4684,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1016 84),(R (R Z5527 u93 93) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1984 7),(R Z6899 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3424,(R Z7559 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z415 65),(R Z4999 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),(R (R Z5690 u100 100) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7057,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3666,(R Z7745 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z638,(R Z5277 u107 107),Z638,Z638⟩,⟨(R u84 Z1431 84),Z6720,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2662,Z7193,Z2662,Z2662⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4411 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z5424 u93 93) u112 112),Z882,Z882⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6833,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7418,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4925 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R (R Z5569 u93 93) u112 112),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6932,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3500,Z7607,Z3500,Z3500⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5040 u112 112) u124 124),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1235,(R (R Z5797 u107 107) u112 112),Z1235,Z1235⟩,⟨(R u46 Z2456 46),Z7100,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3762,(R Z7767 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z686,(R Z5302 u127 127),Z686,Z686⟩,⟨(R Z1547 u93 93),Z6742,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2825,(R Z7238 u28 28),Z2825,Z2825⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4492 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R (R Z5453 u100 100) u127 127),Z915,Z915⟩,⟨(R (R Z1816 u100 100) u107 107),Z6851,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z3323,(R (R Z7451 u28 28) u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z330 71),(R Z4950 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R Z5619 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,(R Z6961 u28 28),Z2083,Z2083⟩,⟨Z3564,(R Z7646 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z514 u12 12),(R Z5207 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5822 u112 112) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7132 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3829,(R Z7825 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z720 7),(R Z5332 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6759,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2878,Z7273,Z2878,Z2878⟩,Z4244⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4644 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1000 84),(R Z5498 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6882,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z3373,(R Z7481 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R Z4973 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5650 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,(R (R Z6999 u28 28) u52 52),Z2209,Z2209⟩,⟨Z3619,Z7707,Z3619,Z3619⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5235 u100 100),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1378,(R (R Z5851 u112 112) u127 127),Z1378,Z1378⟩,⟨Z2626,Z7158,Z2626,Z2626⟩,Z3875⟩,⟨⟨Z774,(R Z5360 u100 100),Z774,Z774⟩,⟨Z1640,Z6784,Z1640,Z1640⟩,⟨(R Z2926 u118 118),(R Z7322 u28 28),(R Z2926 u118 118),(R Z2926 u118 118)⟩,(R Z4287 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4362 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z5403,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z6812,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3021 57),Z7400,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4688 u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1020 84),(R (R Z5551 u93 93) u107 107),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1992 7),Z6904,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3430,Z7580,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),(R Z5023 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5695 u100 100),Z1212,Z1212⟩,⟨Z2404,(R Z7072 u28 28),Z2404,Z2404⟩,⟨Z3690,(R Z7749 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5284 u107 107) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1461,Z6726,Z1461,Z1461⟩,⟨(R u84 Z2696 84),(R Z7200 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4423 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z5431 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z6838,Z1765,Z1765⟩,⟨Z3231,(R Z7432 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),Z4934,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5575 u93 93) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2035,(R Z6936 u28 28),Z2035,Z2035⟩,⟨Z3506,Z7613,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z477 76),(R Z5046 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),(R Z5802 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7106,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3778,Z7788,Z3778,Z3778⟩⟩,⟨⟨(R Z700 u110 110),(R Z5311 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1557,Z6747,Z1557,Z1557⟩,⟨Z2834,(R Z7249 u28 28),Z2834,Z2834⟩,Z4223⟩⟩,⟨⟨⟨Z88,(R (R Z4594 u107 107) u112 112),Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5480 u107 107) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,Z6857,Z1825,Z1825⟩,⟨Z3328,Z7458,Z3328,Z3328⟩⟩,⟨⟨Z334,(R Z4954 u100 100),Z334,Z334⟩,⟨Z1129,(R (R Z5624 u107 107) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R Z6969 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3572,Z7653,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z522 76),Z5214,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1336 u122 122),(R Z5827 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7140,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3837,(R Z7846 u52 52),Z3837,Z3837⟩⟩,⟨⟨(R u71 Z733 71),(R Z5337 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6764,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7284,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4255⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4650 u112 112),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1004 84),(R (R Z5508 u124 124) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),(R Z4979 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R (R Z5675 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2299 46),(R Z7020 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3642,Z7713,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z593 76),Z5241,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R Z5860 u124 124),Z1388,Z1388⟩,⟨(R Z2635 u52 52),Z7166,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3883⟩,⟨⟨Z782,(R (R Z5383 u107 107) u112 112),Z782,Z782⟩,⟨Z1652,Z6788,Z1652,Z1652⟩,⟨(R u57 Z2939 57),Z7336,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4387 u93 93) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3031 57),Z7404,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4707 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1046 u53 53),(R (R (R Z5557 u93 93) u107 107) u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z6912,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),Z5030,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R Z5706 u100 100) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2413,Z7077,Z2413,Z2413⟩,⟨Z3696,(R Z7754 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z654,(R Z5290 u124 124),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z6731,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u117 Z2757 117),Z7207,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z5441 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,(R Z6842 u28 28),Z1771,Z1771⟩,⟨(R u126 Z3305 126),Z7439,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4938 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5589 u100 100) u107 107),Z1105,Z1105⟩,⟨Z2049,Z6940,Z2049,Z2049⟩,⟨Z3522,Z7618,Z3522,Z3522⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z5193,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R u121 Z1271 121),(R (R Z5810 u107 107) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2516 57),Z7121,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3789,Z7800,Z3789,Z3789⟩⟩,⟨⟨(R Z704 u110 110),(R Z5315 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1564,Z6751,Z1564,Z1564⟩,⟨(R Z2849 u53 53),(R (R Z7255 u28 28) u52 52),(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4618 u107 107) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z5486 u124 124),Z943,Z943⟩,⟨(R (R Z1843 u44 44) u52 52),Z6866,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3341,Z7462,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z338 7),Z4961,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5630 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z6982 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3593,(R Z7689 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z573 76),(R Z5222 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1340 u122 122),(R Z5836 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2596,Z7147,Z2596,Z2596⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R Z5345 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6773,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2911,Z7293,Z2911,Z2911⟩,Z4264⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4666 u112 112) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5514 u93 93) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1963 102),Z6890,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3386,Z7515,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z370 71),Z4985,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R Z5680 u100 100) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,Z7040,Z2334,Z2334⟩,⟨Z3649,(R Z7725 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z615,(R (R Z5249 u100 100) u107 107),Z615,Z615⟩,⟨Z1392,(R (R Z5872 u124 124) u127 127),Z1392,Z1392⟩,⟨Z2644,(R Z7178 u28 28),Z2644,Z2644⟩,(R Z3939 u107 107)⟩,⟨⟨Z787,(R (R Z5389 u107 107) u127 127),Z787,Z787⟩,⟨Z1656,Z6793,Z1656,Z1656⟩,⟨(R u57 Z2947 57),(R Z7355 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4334 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z801 76),(R Z5395 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1666 1),Z6800,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2961 121),Z7370,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4675,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5524 u93 93) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6895,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z3415,(R (R Z7529 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z396 1),(R Z4994 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1196,(R (R Z5686 u100 100) u127 127),Z1196,Z1196⟩,⟨(R (R Z2346 u110 110) u125 125),Z7048,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3661,(R (R Z7739 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨Z626,(R Z5255 u100 100),Z626,Z626⟩,⟨(R u84 Z1425 84),Z6717,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2655,Z7188,Z2655,Z2655⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4396 u93 93) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5417 u124 124) u127 127),Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6829 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7414,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4921,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5565 u93 93) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6923,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3475,(R Z7596 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5036 u112 112),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u84 Z1226 84),(R (R Z5794 u107 107) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7096,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3754,(R (R Z7761 u28 28) u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5296 u112 112) u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1544 126),(R Z6738 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7222,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4478 u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5449 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6848,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3320,(R Z7447 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z327 71),Z4946,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R (R Z5596 u100 100) u124 124),Z1116,Z1116⟩,⟨(R u102 Z2059 102),Z6954,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3547,(R Z7633 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z493,Z5203,Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5818 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7129 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3826,(R Z7817 u52 52),Z3826,Z3826⟩⟩,⟨⟨(R u7 Z714 7),(R Z5326 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,Z6756,Z1584,Z1584⟩,⟨(R u117 Z2863 117),Z7267,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4234⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨(R u84 Z997 84),(R (R Z5493 u112 112) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6875,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3357,Z7471,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4967 u93 93) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5641 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6995 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3614,(R (R Z7695 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5232 u93 93),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1364 u28 28),(R (R Z5842 u112 112) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7155,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3864⟩,⟨⟨(R u71 Z751 71),(R Z5355 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z6781,Z1637,Z1637⟩,⟨Z2923,Z7300,Z2923,Z2923⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4344 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5400 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6809,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3018,(R Z7381 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),(R Z4685 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1017 84),(R (R Z5529 u93 93) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z6900,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3425,(R Z7568 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5000 u100 100) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1204 u20 20),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z7058 u28 28),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3668,(R (R Z7746 u28 28) u52 52),Z3668,Z3668⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5278 u107 107) u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u76 Z1432 76),(R Z6721 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2663,Z7195,Z2663,Z2663⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4415 u93 93) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z884,(R Z5425 u93 93),Z884,Z884⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6834,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7421 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4929,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R (R Z5570 u93 93) u112 112) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6933,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3501,(R Z7610 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z472,(R (R Z5041 u112 112) u127 127),Z472,Z472⟩,⟨(R u57 Z1239 57),(R (R Z5799 u107 107) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2458 46),Z7101,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3763,(R (R Z7768 u28 28) u52 52),Z3763,Z3763⟩⟩,⟨⟨Z689,Z5304,Z689,Z689⟩,⟨Z1553,Z6743,Z1553,Z1553⟩,⟨Z2830,Z7240,Z2830,Z2830⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4506 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R (R Z5474 u107 107) u112 112),Z917,Z917⟩,⟨(R Z1817 u107 107),Z6853,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3324,(R Z7452 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z331 71),(R Z4951 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5620 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2095 57),Z6963,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3566,(R Z7647 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z515 u12 12),(R Z5208 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1319,Z5823,Z1319,Z1319⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7134 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3830,(R Z7830 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5333 u93 93) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6761,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2888,Z7275,Z2888,Z2888⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4645 u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),(R Z5501 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1902 102),(R Z6883 u52 52),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3375,Z7482,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R Z4976 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5652 u124 124) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),Z7002,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3620,(R Z7710 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5238 u107 107),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1379,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1379,Z1379⟩,⟨Z2632,(R Z7161 u52 52),Z2632,Z2632⟩,Z3880⟩,⟨⟨(R Z779 u12 12),(R (R Z5361 u100 100) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1641,Z6785,Z1641,Z1641⟩,⟨(R Z2927 u118 118),Z7324,(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4288 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4363 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5405,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6813,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3022 57),(R Z7401 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4691 u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1021 84),(R (R (R Z5552 u93 93) u107 107) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1993 7),(R Z6907 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3441,Z7581,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R Z5024 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R (R Z5696 u100 100) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2405,Z7073,Z2405,Z2405⟩,⟨Z3691,(R Z7751 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z651 u93 93),(R Z5285 u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6728,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u84 Z2699 84),Z7201,(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4435 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z5435,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1767,(R Z6839 u28 28),Z1767,Z1767⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7434 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4935 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5576 u93 93) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2036,Z6937,Z2036,Z2036⟩,⟨Z3517,Z7615,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z478 76),(R Z5049 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1250 57),(R (R Z5805 u107 107) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2507,Z7110,Z2507,Z2507⟩,⟨Z3780,(R Z7789 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5312 u124 124) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1558,Z6748,Z1558,Z1558⟩,⟨Z2842,(R Z7250 u28 28),Z2842,Z2842⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z5481 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z6860,Z1831,Z1831⟩,⟨Z3333,(R Z7459 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),Z4958,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5625 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6970,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3579,(R Z7671 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z525 76),(R Z5215 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1337 u122 122),(R Z5830 u124 124),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7143 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3840⟩,⟨⟨(R u71 Z736 71),(R (R Z5339 u93 93) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z6766,Z1606,Z1606⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7285 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4654 u112 112),Z194,Z194⟩,⟨(R u84 Z1005 84),(R (R Z5509 u93 93) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1951 102),Z6887,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3382,(R Z7502 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z367 71),(R Z4982 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5677 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2302 46),Z7028,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3644,Z7715,Z3644,Z3644⟩⟩,⟨⟨Z599,Z5242,Z599,Z599⟩,⟨Z1389,(R (R Z5862 u124 124) u127 127),Z1389,Z1389⟩,⟨(R Z2637 u52 52),(R Z7170 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3886⟩,⟨⟨(R Z783 u12 12),(R Z5384 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1653,Z6790,Z1653,Z1653⟩,⟨(R u57 Z2941 57),(R Z7343 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4391 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5410 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6818,Z1706,Z1706⟩,⟨(R u57 Z3032 57),Z7406,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4722 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1049 u53 53),(R (R Z5559 u93 93) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),(R Z6915 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3469,(R Z7591 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z436,Z5031,Z436,Z436⟩,⟨(R u84 Z1221 84),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2423,(R Z7080 u52 52),Z2423,Z2423⟩,⟨Z3716,(R Z7756 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u46 Z656 46),(R Z5291 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1473 u61 61),Z6733,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u117 Z2758 117),Z7210,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R (R Z5445 u100 100) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R Z6843 u28 28),Z1773,Z1773⟩,⟨(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z7442 u52 52),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R (R Z3315 u112 112) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,(R Z5590 u100 100),Z1107,Z1107⟩,⟨(R Z2052 u38 38),Z6941,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3528,(R Z7621 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z483,Z5195,Z483,Z483⟩,⟨(R u121 Z1276 121),(R (R Z5814 u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),Z7122,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3818,(R Z7801 u52 52),Z3818,Z3818⟩⟩,⟨⟨Z705,Z5319,Z705,Z705⟩,⟨Z1566,Z6752,Z1566,Z1566⟩,⟨Z2850,(R Z7256 u28 28),Z2850,Z2850⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4621 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z5487 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6867 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3351,Z7463,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),Z4963,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5631 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6985,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3594,(R Z7690 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5223 u93 93) u100 100),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1341,(R (R Z5837 u124 124) u127 127),Z1341,Z1341⟩,⟨Z2602,(R Z7150 u52 52),Z2602,Z2602⟩,Z3860⟩,⟨⟨(R u71 Z745 71),Z5346,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6774,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2912,Z7294,Z2912,Z2912⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4667 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1009 84),(R Z5515 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6891 u28 28),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z3388,Z7517,Z3388,Z3388⟩⟩,⟨⟨Z387,Z4986,Z387,Z387⟩,⟨Z1182,(R Z5681 u100 100),Z1182,Z1182⟩,⟨Z2336,(R Z7043 u28 28),Z2336,Z2336⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z618,(R Z5250 u100 100),Z618,Z618⟩,⟨Z1393,Z6713,Z1393,Z1393⟩,⟨Z2645,Z7179,Z2645,Z2645⟩,(R Z3947 u112 112)⟩,⟨⟨(R u76 Z790 76),(R Z5390 u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1657,Z6794,Z1657,Z1657⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7356 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4312 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28721 ok28721)
