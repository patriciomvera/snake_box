import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 7969741119849947774998) (lf 90117)) (node (lf 100067236438178) (lf 136353133035596) (lf 100067236438178) (lf 100067236438178)) (node (lf 126458200178882) (lf 8412553067204515938358) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911075) (lf 1103512760656707606) (lf 16040911075) (lf 16040911075))) (node (node (lf 80999653353768227677749252) (lf 94567328481320) (lf 8191183122324250886182) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 918820094346887196) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 8412670166292385923136) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1130507971886301232) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1008923973604081750) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1026937269984591912) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650839) (lf 963886876946251860) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 6125012661583527231496) (lf 3293449) (lf 3293449))) (node (node (lf 10537361549) (lf 100067638165556) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309471) (lf 1026915281496997932) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701855) (lf 1103489669972656136) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 8191048000041778364428) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3424627) (lf 6789149501329412243482) (lf 1597579)) (node (lf 10920724715757726105608) (lf 14362329174) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 8265060179407863906358) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 134701314785316) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 7453340390867895566392) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 837764092583575592) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1026926276613275712) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1103500668310323256) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087049461892) (lf 128651317035019) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 125352782102568) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764553) (lf 9150593984532266614870) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326229) (lf 7969741112153366380552) (lf 3326229) (lf 3326229))) (node (node (lf 1302679) (lf 112162400469046) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 7527136372163099492404) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 1130494775330652172) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195205) (lf 828739302619283468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 327691) (lf 909820588183601188) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 15436071014) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 1035927978309894198) (lf 129207314784459) (lf 129207314784459)) (node (lf 1126029114627145898) (lf 138003608223780) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 8781623064364780814404) (lf 1433739)) (node (lf 12550824099) (lf 1035926877187244072) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 8412679177889687191624) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 1103500669115629636) (lf 16712130777) (lf 16712130777))) (node (node (lf 117659959222418) (lf 126454307012636) (lf 117659959222418) (lf 117659959222418)) (node (lf 136352328261814) (lf 7379535393577343860780) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 9150612004428334268512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 855758701360300040) (lf 3227941) (lf 3227941))) (node (node (lf 105563720745104) (lf 125356808634426) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926681079912863791333380) (lf 8043699249423435006004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1130496974890811412) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 7969741118750436147220) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827576452) (lf 15301959780) (lf 999906875724562468) (lf 109960827576452)) (node (lf 11812577420) (lf 810733703289798684) (lf 11812577420) (lf 11812577420)) (node (lf 121509793849541) (lf 981886981804605498) (lf 121509793849541) (lf 121509793849541)) (node (lf 1949872) (lf 1130534359494672422) (lf 1949872) (lf 1949872))) (node (node (lf 1187977) (lf 918844284475113544) (lf 1187977) (lf 1187977)) (node (lf 134152566751380) (lf 981890277923356712) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002017000365523092) (lf 954875279644983372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040449) (lf 5460866824533992112136) (lf 1040449) (lf 1040449))) (node (node (lf 120409073885339) (lf 15435874344) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1130480481410842632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506477) (lf 7969660049559096819724) (lf 3506477) (lf 3506477))) (node (node (lf 29139809902627) (lf 112163608428616) (lf 29139809902627) (lf 29139809902627)) (node (lf 7822338331541218279556) (lf 8486484157588052852788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 195719848542244) (lf 1130494776001740822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473755) (lf 882786896194338836) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 8191120063133374562326) (lf 155659)) (node (lf 1035927981531652258) (lf 123159530176596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 7822284278442500816950) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130494776270176282) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 105557411561483) (lf 882796791798988838) (lf 112709673787525)) (node (lf 16040452263) (lf 954848891365916700) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 8043744292016778559552) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 138000521101360) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1053962168901124186) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1008923970718318632) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 9150593983432754987092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 747672307484622856) (lf 3244301) (lf 3244301))) (node (node (lf 10537312397) (lf 116560312827956) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299262110) (lf 1116987274044571692) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451359) (lf 137997836746760) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 909804095509135372) (lf 3440955) (lf 3440955)))) (node (node (node (lf 873787397950750852) (lf 3252619) (lf 7010528444612839030810) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 136354072559706) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 8265105215404137693238) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 138000520839204) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385041) (lf 1116991672963498036) (lf 7969876246530466807864) (lf 385041)) (node (lf 864788446912544912) (lf 954857684640038952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 1053947874377547840) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 1130511271360757822) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650327059) (lf 10469310492) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 6862999537914772619308) (lf 35737953542185) (lf 35737953542185)) (node (lf 136903762043081) (lf 1035945570495938646) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277079) (lf 765686708812726280) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8412580087702768582708) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 1103483073171226636) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490121) (lf 747678904554389524) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 855780690384781348) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 774704900767809564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 7822284280641524072506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 1130500274633703462) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695919) (lf 102263037575179) (lf 1695919) (lf 1695919)) (node (lf 31339638579237) (lf 864791188308672552) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531272257522401300) (lf 963880279876485192) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056427) (lf 1103500669518282826) (lf 2056427) (lf 2056427))) (node (node (lf 50029725442067) (lf 11543085096) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629418) (lf 8633913990591875072044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765570287405265141786) (lf 9150639026026098540640) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 8191327221019652587528) (lf 3260711) (lf 3260711))) (node (node (lf 123158188507280) (lf 12483280954) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289283) (lf 7896161325630509187124) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 1103486372243030036) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 7010555462912068419604) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109960827576452) (lf 1032199) (lf 999917870841004068) (lf 109960827576452)) (node (lf 4228259887) (lf 7896026204447548293148) (lf 4228259887) (lf 4228259887)) (node (lf 120960038027460) (lf 1053944575842664506) (lf 120960038027460) (lf 120960038027460)) (node (lf 811091) (lf 1130507971483648042) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1026930675532202056) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 105561572507688) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856315822162) (lf 8486484170782192386124) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3162371) (lf 7969624018563054534664) (lf 3162371) (lf 3162371))) (node (node (lf 6862900449933387776138) (lf 98967589650476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 954857687458938924) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 1130485978969063432) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 675616912335618060) (lf 3244337) (lf 3244337))) (node (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 9150593965840568942644) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789637) (lf 1103483073842315286) (lf 15369789637) (lf 15369789637)) (node (lf 3277151) (lf 909808493958610964) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3539307) (lf 7969822184643240591382) (lf 548899)) (node (lf 31339370061863) (lf 136353669906516) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564270277) (lf 8633941017687197483062) (lf 14564270277) (lf 14564270277)) (node (lf 2040039) (lf 1130504671874973722) (lf 2040039) (lf 2040039))) (node (node (lf 95118293049477) (lf 136347495235595) (lf 7969786166841337839658) (lf 95118293049477)) (node (lf 35737416605737) (lf 1008892086894460956) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 8634058116775067467840) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1130534360165761072) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283283) (lf 1053965467436007520) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 1008926169741606952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 1035944470984310868) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 882780298319003656) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 7896026217641687826484) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658223678075989245982) (lf 1130525561388253192) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162431) (lf 6789167508031340363788) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 765703198936973348) (lf 2483101701)) (node (lf 102816082665643) (lf 128657893703776) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 8634058111277509328950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 134703328296996) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647199) (lf 918834388870463542) (lf 972878680488017976) (lf 647199)) (node (lf 3959873587) (lf 1053936877918584872) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 8265060189303468556360) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1103500668712976446) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238822162438) (lf 105563585773596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308769138242404392) (lf 7896017206044386557996) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 8191147077034557440008) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 864790092957876276) (lf 14161633475) (lf 14161633475)) (node (lf 6510338137) (lf 137998105182220) (lf 6510338137) (lf 6510338137)) (node (lf 3342667) (lf 882786895388770324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 14227767303) (lf 855785088431357988) (lf 319495)) (node (lf 24741897609229) (lf 6715389547731715719196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 1103489671985922086) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 963875879145439243) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869924) (lf 1116992771199516712) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 8634085142770878251080) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 134704670638160) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 12885426216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 8412580083304722071596) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 9150639028225121796196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457321) (lf 6124985642184786214924) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 117660629778496) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 9150539922645040398388) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 134700107169812) (lf 15772475619) (lf 15772475619)) (node (lf 3408215) (lf 7010591491709087449108) (lf 3408215) (lf 3408215)))) (node (node (node (lf 614411) (lf 819740903416971292) (lf 7010528451209908797478) (lf 614411)) (node (lf 7449468971) (lf 819740902544556060) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 900825487046672448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 138000118448170) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 1026932874555457612) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 1026930672914726952) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 9150611993433217990732) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 6789068426640514777096) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539877081226) (lf 117659287601196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608588390430) (lf 8486484153190006341676) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832804045) (lf 1103473177297993736) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 675616915288408076) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 136352864600136) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430101699) (lf 8634112153373526245428) (lf 14430101699) (lf 14430101699)) (node (lf 13208400242012121219110) (lf 1103492969447112726) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 693636808403271702) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 7969876227838769135638) (lf 1335429)) (node (lf 26940786647049) (lf 125358687682646) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270217) (lf 7896107283534492270646) (lf 14564270217) (lf 14564270217)) (node (lf 1876169) (lf 137999044706330) (lf 1876169) (lf 1876169))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 7010591507102250238000) (lf 6346382602072256233604)) (node (lf 11215908654132681310224) (lf 1053928083168247836) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396644407632502292496) (lf 8634085138372831739968) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 1130511270958104632) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 125352782102539) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 119855223881768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 8412697199984778100822) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 6494001586253917896712) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 12080627764) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 9150404814656219037748) (lf 12953575601) (lf 12953575601)) (node (lf 123710025162959) (lf 1130485979237498892) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309887) (lf 792710505600253964) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 972868784883023908) (lf 4630618117)) (node (lf 129205167038635) (lf 136354743648356) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 8486511180285328752694) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207851638955) (lf 16844980260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 972881979022901310) (lf 1302673)) (node (lf 12148170899) (lf 864790088797028392) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 8265096218100487585864) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 1130534361105285182) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184565) (lf 810742499382820908) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117012018962530504) (lf 1026940570264436826) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440925) (lf 828737103596027912) (lf 3440925) (lf 3440925))) (node (node (lf 12953297041) (lf 116560715481146) (lf 12953297041) (lf 12953297041)) (node (lf 55530505183301) (lf 8043681235024925491252) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321433) (lf 1130485979774369812) (lf 15101321433) (lf 15101321433)) (node (lf 3178833) (lf 1071938082556903444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 14630469643) (lf 972881979022753828) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 918836587021303866) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 137999850012710) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1026926277485690944) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112755220) (lf 981886979388424232) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510330671253) (lf 1035937873914544200) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523604031) (lf 1103503968992739416) (lf 8523604031) (lf 8523604031))) (node (node (lf 102815008792731) (lf 14362001448) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 7527172396562072010796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675210) (lf 1053968765098475622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 126456722931776) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8486466143189543338036) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 1130488178931875862) (lf 15772442787) (lf 15772442787)) (node (lf 3342681) (lf 8191183112428646236180) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1663115) (lf 1116978477548142603) (lf 7231952430489609371686) (lf 1663115)) (node (lf 11879702699) (lf 8486367050803601473564) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 918839885556187200) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 1103512761998884906) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1117004865827602472) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134423) (lf 1117004866230616140) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 8191020976244990836744) (lf 3178761) (lf 3178761))) (node (node (lf 156132597514252) (lf 126455380754476) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691405471) (lf 8634085127377715462188) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1130500272620437512) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 6493947545257412608012) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 119860458373196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117661570236610) (lf 1116991672091082804) (lf 117661570236610) (lf 117661570236610)) (node (lf 1958119) (lf 1103500666028621846) (lf 1958119) (lf 1958119)) (node (lf 3457381) (lf 792716001010810902) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 6494019608349008805910) (lf 155653)) (node (lf 126455515504802) (lf 13691240524) (lf 126455515504802) (lf 126455515504802)) (node (lf 1646665) (lf 8633913996089433210934) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 1130534358420930582) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 98965375057960) (lf 8781478932684030279718) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 7896161312436369653788) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 8634031095177303195712) (lf 1695947) (lf 1695947)) (node (lf 2056419) (lf 1103492971191943216) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 117657073336406) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1117009263874179112) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 9150566961834990714964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 6272586614173472079880) (lf 3326217) (lf 3326217))) (node (node (lf 14832345243) (lf 105565196386356) (lf 14832345243) (lf 14832345243)) (node (lf 7084410014100092207262) (lf 8634112148975479734316) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909938767) (lf 1130511267736879112) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178809) (lf 747674506507878412) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3473779) (lf 7969741122048971030554) (lf 1335443)) (node (lf 10920724719606218129416) (lf 123159932829786) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270217) (lf 9150503894947532996662) (lf 14564270217) (lf 14564270217)) (node (lf 61030076801099) (lf 137999849668644) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 139275) (lf 94567329153068) (lf 7969849224932702535736) (lf 139275)) (node (lf 12953460909) (lf 864785690750451752) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 9150620994035402981440) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 1103503966845255736) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230220957683957892) (lf 128652189614186) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558569) (lf 1117021358502264872) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043093) (lf 1008923972731666518) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 6494019600652427411464) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 116560447045686) (lf 1564831) (lf 1564831)) (node (lf 1614019) (lf 7822284277342989189172) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 1103475376589717516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227973) (lf 7231979437793722482700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 1138728) (lf 972870983906312228) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 136355146301546) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 9150639002936354357302) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444022773874507946) (lf 138004682096676) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695883) (lf 100064887291958) (lf 999917870841004112) (lf 1695883)) (node (lf 12550824083) (lf 1116991671687872552) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 8486466154184659615816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130745) (lf 1103503967650562116) (lf 16712130745) (lf 16712130745))) (node (node (lf 117659959279767) (lf 128653330300956) (lf 117659959279767) (lf 117659959279767)) (node (lf 136352328261812) (lf 7527109346167288709164) (lf 136352328261812) (lf 136352328261812)) (node (lf 1558297154224275530) (lf 1026943868799320160) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7969849198544423469064) (lf 3162407) (lf 3162407))) (node (node (lf 123155906789520) (lf 126456320278586) (lf 123155906789520) (lf 123155906789520)) (node (lf 97926681115943860034904068) (lf 8265060178308352278580) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 1103478675661520916) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 8191102047635353419796) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960827576452) (lf 15435874315) (lf 999910174259494948) (lf 109960827576452)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1008908579568877626) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1130500274902138922) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 954873081494143048) (lf 11879456905) (lf 11879456905)) (node (lf 134152768102548) (lf 1008911876090232872) (lf 134152768102548) (lf 134152768102548)) (node (lf 9003002018649834291348) (lf 8265105227498765598796) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 991329) (lf 630578717038575624) (lf 991329) (lf 991329))) (node (node (lf 102815008776339) (lf 15704342568) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244535) (lf 9150503889449974857772) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 1103463281693196296) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 8191020978444014092300) (lf 3522861) (lf 3522861))) (node (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9150566944242804670516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603336999258325028) (lf 1130496975025029142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490139) (lf 7969876226739257507860) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 792716003158392854) (lf 286731)) (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 8043645207327418089526) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1130496975293464602) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 116557561364520) (lf 7969876236634862157862) (lf 95118293082253)) (node (lf 16040583343) (lf 8043744272225569259548) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 8634040102376557953088) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 1103500667773452336) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 1117012562409111563) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 1035945568885194792) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1008922873220038740) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 765686706262540296) (lf 3260685) (lf 3260685))) (node (node (lf 14832345237) (lf 117659824472116) (lf 14832345237) (lf 14832345237)) (node (lf 864796144030826654) (lf 7084369478396991160372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 1103500665089097736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 972854491231846412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3375481) (lf 7231952423892539605018) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 14630764634) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 8486466144289054965814) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 134702522892324) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647185) (lf 98964502642699) (lf 8191237175415384080440) (lf 647185)) (node (lf 1466419) (lf 981879282806915112) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1116998269160849472) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 1103492972131467326) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023605) (lf 7084360466799689891884) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622493385) (lf 1053959969005453398) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293463) (lf 8191120055436793167880) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (node (lf 1663171) (lf 8486367063997741006900) (lf 1663171) (lf 1663171)) (node (lf 1004422578034032798) (lf 1130507969470382092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162443) (lf 792714901499183124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 882786900221427845) (lf 12483387450) (lf 882802288551657508) (lf 882786900221427845)) (node (lf 1417261) (lf 819740897712603164) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 8043645209526441345082) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 1103483074916057126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837191354318986) (lf 102263910547514) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 31339638579221) (lf 918834384642424872) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530437) (lf 8265123239698251857992) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 1130522267282505802) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 12080021544) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 837764097147093036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350219) (lf 1053965466563592288) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))) (node (node (lf 123158188490896) (lf 109964048269376) (lf 123158188490896) (lf 123158188490896)) (node (lf 125907840311491) (lf 8043735278220454035508) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 1130507970007253012) (lf 15772459235) (lf 15772459235)) (node (lf 3490133) (lf 7453277320681902964756) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 1032203) (lf 1071975465952673828) (lf 106507)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 1116994970625966138) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 1130511270018580522) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 954875280517398604) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 918844280247222312) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 981896877409255500) (lf 14564384979) (lf 14564384979)) (node (lf 3187075) (lf 666607514057605128) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 109962706092076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 8265105209906579554348) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1130488177992351752) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 6272568601973985820684) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275589) (lf 125357748158536) (lf 55528894275589) (lf 55528894275589)) (node (lf 14430052547) (lf 1008905281033994292) (lf 14430052547) (lf 14430052547)) (node (lf 134155788370116) (lf 1103486372377247766) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293535) (lf 7969903248337021779988) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 7453340372176197894166) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 14228111444) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646789) (lf 9150449851752004452406) (lf 1646789) (lf 1646789)) (node (lf 1892553) (lf 1130507970409906202) (lf 1892553) (lf 1892553))) (node (node (lf 112710479093893) (lf 8456044555) (lf 7010591503803715354666) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 9150611967044938924060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750363153) (lf 9150566950839874437184) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 1103486374658949176) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626117) (lf 123153758814219) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1035947767908483112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 9150639019429028773972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 972852292208590856) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 8264961099116549947444) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 1130534357481406472) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211583) (lf 7010528436916257636364) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 792724797103849508) (lf 4630585349)) (node (lf 129204361732267) (lf 136354475212896) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 9150566945342316298294) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 134703730999332) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 954863185889493046) (lf 999900278654894136) (lf 647215)) (node (lf 12282405043) (lf 1116987273641295912) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 8633995070778330677320) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 1130522266477199422) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 109961632350236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288719541) (lf 8043591158634331406380) (lf 106115288719541) (lf 106115288719541)) (node (lf 9150593986187843240136) (lf 1008926171754922074) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3244315) (lf 7010591485112017682440) (lf 3244315) (lf 3244315))) (node (node (lf 12953313437) (lf 12214845494) (lf 12953313437) (lf 12953313437)) (node (lf 15235375299) (lf 7527172400960118521908) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1103500665357533196) (lf 6510338129) (lf 6510338129)) (node (lf 3440973) (lf 909808493555646484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 882806686598234148) (lf 1122313)) (node (lf 26941055082509) (lf 6862963500321660567580) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 864793391492759610) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 1103492970520854566) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869908) (lf 100064014286888) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510599237829) (lf 9150593976835685220424) (lf 121510599237829) (lf 121510599237829)) (node (lf 16779215068) (lf 138003608223824) (lf 16779215068) (lf 16779215068))) (node (node (lf 85232590957989897477251082) (lf 13422362664) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 8633941012189639344172) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 1053967665586847844) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 119859653066816) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 954862085505450036) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 137998642053140) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 7231952420594004721684) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155211) (lf 963856091493089308) (lf 6789194543922755797030) (lf 1155211)) (node (lf 4228243495) (lf 837755301054070812) (lf 4228243495) (lf 4228243495)) (node (lf 120960037978252) (lf 7896125303430559924288) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056437) (lf 1103500667370799146) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 954875276826345512) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667287) (lf 1035940072937799756) (lf 16577667287) (lf 16577667287)) (node (lf 3318163) (lf 7010429355525432049672) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 119858310889516) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 9150566939844758159404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1130494775062216712) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 693631310845132812) (lf 3473717) (lf 3473717))) (node (node (lf 56628540203047) (lf 13422805064) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843523) (lf 1035926878798266420) (lf 15503843523) (lf 15503843523)) (node (lf 1612353544697692198) (lf 1130514567211335702) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3375461) (lf 6125012669280108625942) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 765696601867190298) (lf 1597573)) (node (lf 31338833158153) (lf 126458199326806) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646729) (lf 8265042165009354391606) (lf 1646729) (lf 1646729)) (node (lf 16711983305) (lf 1103500666297057306) (lf 16711983305) (lf 16711983305))) (node (node (lf 7526974222789667537028) (lf 954857688331354156) (lf 7969822198936891752496) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1116978477951549468) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 9150593972437638709312) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 1130514569493037112) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733704834072708) (lf 125353654730852) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 1026943867054456872) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 9150566962934502342742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178773) (lf 6789149491433807593480) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (node (lf 12953526449) (lf 819754096684089396) (lf 12953526449) (lf 12953526449)) (node (lf 123710025162911) (lf 1130488178260787212) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 792726996127137828) (lf 4630683653)) (node (lf 102816082649251) (lf 15301853284) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 9150593966940080570422) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498763978) (lf 134704670638116) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 8191327250706466537534) (lf 1433745)) (node (lf 12550856883) (lf 963869282075574312) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 1117028512710705334) (lf 1103492972534120516) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 119857237147676) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 7084369473998944649260) (lf 105565532897460) (lf 105565532897460)) (node (lf 1117015867454570696) (lf 9150639022727563657306) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3473693) (lf 7969822176946659196936) (lf 3473693) (lf 3473693))) (node (node (lf 15100780689) (lf 117660227125306) (lf 15100780689) (lf 15100780689)) (node (lf 55531042054213) (lf 8265042163909842763828) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305049) (lf 1130488178797658132) (lf 15101305049) (lf 15101305049)) (node (lf 3211601) (lf 6494001592850987663380) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 14630871130) (lf 909834881834975268) (lf 79791760605864921497911300)) (node (lf 11812577450) (lf 774704906270769180) (lf 11812577450) (lf 11812577450)) (node (lf 1495239061920104516) (lf 954865384040333370) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994799) (lf 1103500667102363686) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9731940489) (lf 1053947873035026443) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 1053944574500093992) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 1053952272424058952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 1130525566756962392) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194837147) (lf 14630469672) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998013082) (lf 7896107278036934131756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675162) (lf 1117019159881777254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 128655746220096) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 963869284760207412) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 134700241027094) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359067) (lf 8781478922788425629716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 1116978478823964700) (lf 7453313359374526644262) (lf 1155085)) (node (lf 11879702695) (lf 9150449837458353291292) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 7896161332227578953792) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1130534359763107882) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1026937272601968724) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 112158642372648) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716439) (lf 8265105231896812109908) (lf 16577716439) (lf 16577716439)) (node (lf 3211529) (lf 5682272789415183171592) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 128654404042796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691372719) (lf 9150593961442522431532) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 1103483072902791176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 6789095450437302304780) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952419553286) (lf 123158993305676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 126457663258818) (lf 7084387493895012302902) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911015) (lf 1130522263792844822) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 882787994900398102) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 7010528442413815775254) (lf 286725)) (node (lf 126456052375714) (lf 117661971955796) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852101) (lf 837769594705231926) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 134700509462554) (lf 15504007335) (lf 15504007335))) (node (node (lf 81000834017446539126980612) (lf 100059182333963) (lf 7453340380972290916390) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 8043735265026314502172) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 9150539929242110165056) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1008926172627337306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 116556688949288) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 981901275455766612) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 6789095448238279049224) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 109963242962996) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 9150638997438796218412) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451415) (lf 1130514566271811592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 765688905285795852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3506547) (lf 8191102050933888303130) (lf 1597587)) (node (lf 1400875) (lf 125358956118106) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 918834387998048310) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 138000118136868) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139271) (lf 1026919680415924276) (lf 7453367412465659838520) (lf 139271)) (node (lf 11879686289) (lf 900814488306286632) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1035933475868033088) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 1103512762938409016) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087519248516) (lf 136347898544139) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023607) (lf 128651317035048) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 8486529212276024311894) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211543) (lf 6789167505832317108232) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 117659958689846) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 8043645206227906461748) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 1130496974353940492) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342661) (lf 882782498147827724) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 1071950177184858148) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 15704506474) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 1053942376819408950) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 1130496976098770982) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 981886982677020730) (lf 1433759) (lf 1433759)) (node (lf 6863008549520194945170) (lf 98964502642728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522515988) (lf 8634040106774604464200) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16711884985) (lf 1130534361507938372) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870386419851410) (lf 136349911810076) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 9150621011627589025888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 7969876220142187741192) (lf 3211559) (lf 3211559))) (node (node (lf 123158188507292) (lf 128655343566906) (lf 123158188507292) (lf 123158188507292)) (node (lf 112713432342723) (lf 9150503893848021368884) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806339) (lf 1103483073708097556) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 7453250299084138692628) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13422895236) (lf 15704612970) (lf 118753162035236) (lf 13422895236)) (node (lf 3288719403) (lf 7379517370382741323804) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 9150611983537613340730) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 1103483075184492586) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 963880280748900424) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 1026926274868150312) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8486466156383682871372) (lf 1761367) (lf 1761367)) (node (lf 991297) (lf 6272523563778688778248) (lf 991297) (lf 991297))) (node (node (lf 120409073901723) (lf 16643981352) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 8265096202707324796972) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1130484879457419272) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 8781316788803793485836) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 981883683269722164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603336999258325028) (lf 1103478675795738646) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539291) (lf 8191237155624174780436) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 7231952421693516349462) (lf 286739)) (node (lf 31338833174565) (lf 126458065109076) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477229061658452036) (lf 8265006136212335362102) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1892581) (lf 1130500273828397082) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 119856096297000) (lf 972868784883367974) (lf 112710479126669)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9150548936441364922432) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 1103503966308384816) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 1117012563684425818) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 1117010363385823272) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 9150611997831264501844) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 792708304429416456) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 119858847760436) (lf 14832345229) (lf 14832345229)) (node (lf 860289795624386718) (lf 7379517383576880857140) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105785658228184424664121374) (lf 1130522262853320712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506491) (lf 6789149493632830849036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3408249) (lf 828746999200677914) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 125359358771296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 963870384271835190) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 138001057775652) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253963) (lf 837769590141796359) (lf 909828285167910968) (lf 253963)) (node (lf 3691421747) (lf 1008900880973791272) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 7822338331533634011208) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 1130514569895690302) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524279119913) (lf 7379508371979579588652) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930389) (lf 1117010363788755030) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326231) (lf 6789194527430081380360) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 8633941016587685855284) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 828743699055018004) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 13422911560) (lf 972874282441244708) (lf 73735)) (node (lf 26941055131685) (lf 1116978477548240924) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 8412580091001303466042) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538449985582) (lf 1130504672680280102) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187857) (lf 918839882200645643) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1008906378532012072) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 8634058121173113978952) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056379) (lf 1130525565817438282) (lf 2056379) (lf 2056379))) (node (node (lf 50031738740763) (lf 12214255656) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 7822284272944942678060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350171) (lf 1117015861346893920) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 5682263784414951669772) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 112163071557696) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 8265096207105371308084) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1103489670777962516) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 7969786154746709934100) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 1138814) (lf 6494019617145101828134) (lf 221195)) (node (lf 3154468903) (lf 8486322014807327686684) (lf 3154468903) (lf 3154468903)) (node (lf 112713499443340) (lf 7896107289032050409536) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 1103492970789290026) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 963882479772155980) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 954873077803057192) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 9150593979034708475980) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 6124985639985762959368) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 112161729380396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 963864886713696300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 134699301502984) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 6493929530858903093260) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414894044026257412) (lf 126457259802696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430101705) (lf 9150611980239078457396) (lf 14430101705) (lf 14430101705)) (node (lf 1892455) (lf 1130507970141470742) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 972858889278717972) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 7969849206241004863510) (lf 1138821)) (node (lf 31338833174537) (lf 119861129461846) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495625) (lf 864791192469504054) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 1103492969715548186) (lf 16711999689) (lf 16711999689))) (node (node (lf 112711552835717) (lf 9329164328) (lf 7969822195638356869162) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 1026906485403975708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 981890280339488832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 1130507972423172152) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 1117018059967332363) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1053962166686400552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 1053958869493825620) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 999873890375467016) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 128654940913716) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 8412535051706494795828) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1103463281961631756) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244351) (lf 7969759128750899150860) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 828753594659684388) (lf 1409392645)) (node (lf 102815948431523) (lf 15033417824) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 981884782781349942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 138002265882660) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 963870385144250422) (lf 882809985938522174) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 94566456066088) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 9150503904843137646664) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1130525565012131902) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136901614297269) (lf 8264952087519248678956) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008925627905638600) (lf 8486529214475047567450) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277083) (lf 7231952413996934955016) (lf 3277083) (lf 3277083))) (node (node (lf 15100797085) (lf 105565599039546) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 7822320306140008218676) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 1130525561656688652) (lf 6510288977) (lf 6510288977)) (node (lf 3457357) (lf 972858889278357524) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134925950981) (lf 14228217940) (lf 972878680487821348) (lf 40134925950981)) (node (lf 1351106279510458404) (lf 7527046286976412385308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921869) (lf 7896107285733515526202) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 1130514568285077542) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473609) (lf 1008911876090232843) (lf 3288473609) (lf 3288473609)) (node (lf 11363446580124630417428) (lf 864793387331960872) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510599237781) (lf 1008916276150272072) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735135) (lf 134706147213392) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590957989897410068490) (lf 13690830888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 9150449846254446313516) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 1117018060370149476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 8043744285419708792884) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 1103503964429336596) (lf 15504007331) (lf 15504007331)) (node (lf 3227993) (lf 828743700665794580) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1269899) (lf 1026906486276390940) (lf 7969786164642314584102) (lf 1269899)) (node (lf 7449468967) (lf 8265006121918684200988) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 8043699256020504772672) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1130522265135022122) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 112159515197516) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 981896874993221672) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384919) (lf 9150639015030982262860) (lf 14564384919) (lf 14564384919)) (node (lf 3350935) (lf 7231790284410349322248) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 981879285223211052) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 1130496974085505032) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 6125012663782550487052) (lf 3506485) (lf 3506485))) (node (node (lf 88858040197222780681601030) (lf 116561923440716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909059) (lf 9150639001836842729524) (lf 15503909059) (lf 15503909059)) (node (lf 1892579) (lf 134700241387542) (lf 1892579) (lf 1892579)) (node (lf 3391845) (lf 6272586621870053474326) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 792718200034066458) (lf 1204363)) (node (lf 31339370061833) (lf 128657222615126) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564270277) (lf 900819989488533558) (lf 14564270277) (lf 14564270277)) (node (lf 2040009) (lf 1130525562596212762) (lf 2040009) (lf 2040009))) (node (node (lf 7527046280383705464964) (lf 963864887586111532) (lf 7969849220534656024624) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 810742494416699432) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1008911878103760960) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 134702523088952) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1117021358502264843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 1117015860944044072) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987481672) (lf 981902374967394390) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195157) (lf 7231871349203642138632) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 7084387492795500675124) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245099727) (lf 134699569938444) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 10469212171) (lf 855777391849848868) (lf 4630814725)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 1008906380545622070) (lf 120410282221763) (lf 120410282221763)) (node (lf 1126030764498763946) (lf 138003205521444) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1695889) (lf 1053942377691824182) (lf 972885277557784644) (lf 1695889)) (node (lf 12282388643) (lf 981883680853491752) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 954873080621727816) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 1130514570298343492) (lf 2039929) (lf 2039929))) (node (node (lf 100066162565266) (lf 123155772080156) (lf 100066162565266) (lf 100066162565266)) (node (lf 1116998273120780468) (lf 8264961094718503436332) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454554312) (lf 1053962168028708954) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490077) (lf 8191183105831576469512) (lf 3490077) (lf 3490077))) (node (node (lf 15101075613) (lf 119859250413626) (lf 15101075613) (lf 15101075613)) (node (lf 55531042086981) (lf 9150485879449511854132) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958095064) (lf 134700106809364) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244369) (lf 6789149498030877360148) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205152083120300038) (lf 15033171979) (lf 107757508788260) (lf 9740205152083120300038)) (node (lf 96768634470540) (lf 7527082315773431414812) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495237412451287052) (lf 8486484160886587736122) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1076488969238724782) (lf 1103503965637296166) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187981) (lf 1116998268757737483) (lf 1187981) (lf 1187981)) (node (lf 134152768102578) (lf 1116994970222805032) (lf 134152768102578) (lf 134152768102578)) (node (lf 9003002018649834406036) (lf 1117002667207360584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040505) (lf 1130534362850115672) (lf 1040505) (lf 1040505))) (node (node (lf 102814874558611) (lf 15033172008) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 9150485875051465343020) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 1117021358905032810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391789) (lf 7453151215494289850380) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 136352327729216) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 8265123228703135580212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 137998775910422) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 7231979442191768993812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 24740152582149) (lf 85771236130844) (lf 828753596270444582) (lf 24740152582149)) (node (lf 12819243183) (lf 864776898818342940) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 8043735284817523802176) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 1103483075587145776) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 963886874261880872) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038103) (lf 8486466160781729382484) (lf 14967038103) (lf 14967038103)) (node (lf 3227913) (lf 6272568599774962565128) (lf 3227913) (lf 3227913))) (node (node (lf 156132597465100) (lf 136350985551916) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691372703) (lf 1008900882987483180) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 1130504670667014152) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 7010456379322219577356) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952352403462) (lf 125358016593996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200129730) (lf 7822257256844736544822) (lf 126458200129730) (lf 126458200129730)) (node (lf 2023655) (lf 1103503964563554326) (lf 2023655) (lf 2023655)) (node (lf 3539301) (lf 6789149499130388987926) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 765694405394120726) (lf 548869)) (node (lf 126456052433063) (lf 119860995244116) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 137999044345882) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 100064886702120) (lf 7969849215037097885734) (lf 95117487743109)) (node (lf 12819226791) (lf 8265096193911231774748) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 954868682575216704) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 134701986218032) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 981902372551442472) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 8412724220483030745172) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 7010456377123196321800) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 112162266251316) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144299327646) (lf 1053936879261270060) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451407) (lf 134699301863432) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 855760899175383052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3539315) (lf 6494019610548032061466) (lf 1597603)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 954863185017077814) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 134701985955876) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253969) (lf 1116991671687872523) (lf 882806687403638840) (lf 253969)) (node (lf 12953460881) (lf 918828887084204072) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 9150639008433912496192) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 1130534360702631992) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 136348771008632) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 136347898544168) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930391) (lf 1026938371241181270) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227927) (lf 7010528434717234380808) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 119858981978166) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8265006135112823734324) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1130500272888872972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457353) (lf 675621310382129172) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 12080734260) (lf 828759092217905188) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 16644030584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 1116992771602710582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 1103478676869480486) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 1116994970222805003) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 837769590141796392) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 9150548940839411433544) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 138002265931850) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 10470015004) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8412553061706957799468) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1035951068054077536) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 972852292208951304) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880251736208) (lf 136351925076026) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111478853827) (lf 918833288486420532) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 1130504671472320532) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 7969759133148945661972) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13422952585) (lf 16644137080) (lf 122052099571748) (lf 13422952585)) (node (lf 3288719399) (lf 7527091322972686172188) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 1026922978078392378) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 1130504672948715562) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1008916277022687304) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 1116998268757737512) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 963882478899740748) (lf 52232775720983) (lf 52232775720983)) (node (lf 794689) (lf 6493884492663606050824) (lf 794689) (lf 794689))) (node (node (lf 120409073868947) (lf 1032232) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 8412670155297269645356) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1103464381204840456) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 5682272791614206427148) (lf 3211569) (lf 3211569))) (node (node (lf 55528894308389) (lf 119860189937736) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 8412724202890844700724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848296484) (lf 1130500273559961622) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162463) (lf 8781532965983954173972) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 7453313350578433622038) (lf 548883)) (node (lf 22542605918217) (lf 128657088397396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477229061188648968) (lf 8412580088802280210486) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16711999717) (lf 1103483074110750746) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552868493) (lf 125353654517800) (lf 8191327237512327004198) (lf 112711552868493)) (node (lf 26941189365801) (lf 9150593952646429409308) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 963875881829974080) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056518695862450) (lf 1130525564072607792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 119856096591962) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 117656200593448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1026937271729553492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 828737101985251336) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 123157382692916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 7822239241346715402292) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 1103503963624030216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522875) (lf 7231871351402665394188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 7969822186842263846938) (lf 1409359877)) (node (lf 96218878664867) (lf 126458870415456) (lf 96218878664867) (lf 96218878664867)) (node (lf 99739700883462732043010058) (lf 8265123229802647207990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 138001460477988) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 837769595577647158) (lf 8781560007372927746104) (lf 385055)) (node (lf 3959857203) (lf 1035922479140667432) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 7896125307828606435400) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 138001460625470) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 102265050841116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524816023593) (lf 7822230229749414133804) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762026697) (lf 8412724223781565628506) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 7969786148149640167432) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 128655075131446) (lf 14966579351) (lf 14966579351)) (node (lf 1859779) (lf 9150449850652492824628) (lf 1859779) (lf 1859779)) (node (lf 53332690018385) (lf 134699570298892) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 855765297221894164) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 13691347020) (lf 999895880608120868) (lf 188423)) (node (lf 26941055131661) (lf 85770363011100) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 8633941019886220738618) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538181550126) (lf 1130507971215212582) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 954868679756480523) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 1026920777309929512) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 981894678385999944) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 1130534361910591562) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 12482723880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 8043645201829859950636) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 8634112179761805312100) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408169) (lf 666609713080860684) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 8486457135990288580660) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 1130514567077117972) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 8191147083631627206676) (lf 3359063) (lf 3359063)))) (node (node (node (lf 352267) (lf 85771235426332) (lf 6789167522324991524902) (lf 352267)) (node (lf 4228243499) (lf 8633895967397272535068) (lf 4228243499) (lf 4228243499)) (node (lf 120960038027404) (lf 9150485886046581620800) (lf 120960038027404) (lf 120960038027404)) (node (lf 1666396739890462770) (lf 1130514568553513002) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422773267) (lf 1008918476045942860) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 963880277192015912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967054551) (lf 1008918475173527628) (lf 14967054551) (lf 14967054551)) (node (lf 3252619) (lf 6493920521460625080328) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 116559775957036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96114251527134608856825886) (lf 8265123224305089069100) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101304989) (lf 137997836386312) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 7231799293808627335180) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (node (lf 15503909065) (lf 1026919679543509044) (lf 15503909065) (lf 15503909065)) (node (lf 1612353545167495266) (lf 1103489670912180246) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3342687) (lf 8191327227616722354196) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 882787995705966614) (lf 1204357)) (node (lf 31339370061861) (lf 123159664394326) (lf 31339370061861) (lf 31339370061861)) (node (lf 1777865) (lf 7527172402059630149686) (lf 1777865) (lf 1777865)) (node (lf 2040037) (lf 1130514567479771162) (lf 2040037) (lf 2040037))) (node (node (lf 112711552966797) (lf 819749699509993516) (lf 7969849217236121141290) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 9150638988642703196188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 8412724209487914467392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007221) (lf 1103489673193881656) (lf 2007221) (lf 2007221))) (node (node (lf 117110136348821) (lf 1117018061242564708) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1117012562409111592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1117009264277127252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 6272640657369000624136) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 136351522422836) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 8486322028001467220020) (lf 12953575609) (lf 12953575609)) (node (lf 123710025195679) (lf 1130484879725854732) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 882796790993436708) (lf 2483134469)) (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 8412724203990356328502) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411765419) (lf 16442327076) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 981884783653765174) (lf 7969876249829001691198) (lf 1187979)) (node (lf 12148170915) (lf 819754091852234792) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 918844283602698312) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 1103512763341062206) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532435) (lf 116558702215196) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184567) (lf 8486313016404165951532) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454570708) (lf 9150612001129799385178) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375389) (lf 7453313342881852227592) (lf 3375389) (lf 3375389))) (node (node (lf 15101075615) (lf 109963645616186) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 7896107282434980642868) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321437) (lf 1130534357749841932) (lf 15101321437) (lf 15101321437)) (node (lf 3490125) (lf 999880487445233684) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740061023700435124228) (lf 14362435670) (lf 882809985133166628) (lf 9740061023700435124228)) (node (lf 1351104630041640972) (lf 8264916049926136627228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 8043699252721969889338) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 134701315129382) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 1026926274868150283) (lf 5435957257) (lf 5435957257)) (node (lf 1387137825643986964) (lf 963872580610506792) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 9150611991234194735176) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735103) (lf 138004682096720) (lf 8523735103) (lf 8523735103))) (node (node (lf 87421711769747) (lf 14227767336) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078634) (lf 864785694911365164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 9150639029324633423974) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 6789068428839538032652) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 125357211287616) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8265105214304626065460) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 1130534358286712852) (lf 15772442819) (lf 15772442819)) (node (lf 3277145) (lf 7969822183543728963604) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1400971) (lf 1053928084040663068) (lf 7010591501604692099110) (lf 1400971)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 9150503900445091135552) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 1130525563669954602) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 963886877818667092) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1026932871938015272) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038163) (lf 1053954471447314508) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 7969660047360073564168) (lf 3547567) (lf 3547567))) (node (node (lf 156132597514260) (lf 125355869110316) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691405487) (lf 8412724198492798189612) (lf 106115691405487) (lf 106115691405487)) (node (lf 8265136760400524181660) (lf 1103478674856214536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522869) (lf 6272586616372495335436) (lf 3522869) (lf 3522869))) (node (node (lf 88859811084653856798556166) (lf 117661435084876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909071) (lf 1053941277307781172) (lf 15503909071) (lf 15503909071)) (node (lf 15504007335) (lf 137998776270870) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 765694402843934742) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 6272640667264605274138) (lf 1335435)) (node (lf 10920724719606218145828) (lf 136353804124246) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119310502109321) (lf 7896125297933001785398) (lf 119310502109321) (lf 119310502109321)) (node (lf 136354878750920) (lf 1130534358689366042) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7527046286980976582794) (lf 1116987273641295883) (lf 7969876242132420296752) (lf 7527046286980976582794)) (node (lf 12953460911) (lf 819749693805658152) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 9150611986836148224064) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 138001057972280) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519248530) (lf 1117021359777448042) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772813353) (lf 123153758814248) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227925) (lf 747672310303211528) (lf 3227925) (lf 3227925))) (node (node (lf 1302683) (lf 109963377180726) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 837768495193604148) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 137998104821772) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178821) (lf 7453313345080875483148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 882798990016725028) (lf 9463472261)) (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 1026920779055136822) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126030764498567338) (lf 134705073340452) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1302667) (lf 1116992771199516683) (lf 8191327254005001420868) (lf 1302667)) (node (lf 12282388627) (lf 1008905279020367912) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 8265105225299742343240) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264353848) (lf 134703328395332) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 117658348609682) (lf 125354795368476) (lf 117658348609682) (lf 117658348609682)) (node (lf 136351858475188) (lf 819749698637578284) (lf 136351858475188) (lf 136351858475188)) (node (lf 1794139) (lf 1117012562812010586) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 7231979435594699227144) (lf 3522845) (lf 3522845))) (node (node (lf 15101075601) (lf 123157785346106) (lf 15101075601) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 900818889976905780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1103475377126588436) (lf 1859683) (lf 1859683)) (node (lf 3260753) (lf 7010510426915794632724) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9664798852) (lf 15033524320) (lf 972885277557686308) (lf 9664798852)) (node (lf 11611226252) (lf 9150395794262824747036) (lf 11611226252) (lf 11611226252)) (node (lf 1495239061920055308) (lf 8634058113476532584506) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1958065) (lf 1130525563401519142) (lf 1958065) (lf 1958065))) (node (node (lf 11879456909) (lf 105561572507659) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 102263037575208) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9002984002601856041108) (lf 9150539935839179931724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040481) (lf 1130534363252768862) (lf 1040481) (lf 1040481))) (node (node (lf 120407060603027) (lf 15301640232) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227823600260169882) (lf 900814491930394668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1103458883646619656) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 666609716033650700) (lf 3457325) (lf 3457325))) (node (node (lf 1017911383730471075) (lf 12885934144) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8412670172896167502018) (lf 8412697181293080428596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 195719848542276) (lf 1103473178237517846) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440987) (lf 7453367392674450538516) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 94560953106439) (lf 7969822193439333613606) (lf 42334217805837)) (node (lf 16040468655) (lf 9150485866255372320796) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 8265096213702441074752) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 1130504673351368752) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1008922871206674472) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9150548947436481200212) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 6789077433839769534472) (lf 3260681) (lf 3260681))) (node (node (lf 10537361557) (lf 11543756844) (lf 10537361557) (lf 10537361557)) (node (lf 105015911309487) (lf 9150611975841031946284) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701911) (lf 1130507969201946632) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473719) (lf 7231817308207136849932) (lf 3473719) (lf 3473719))) (node (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200178888) (lf 8043618185729653817398) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892519) (lf 1130525562327777302) (lf 1892519) (lf 1892519)) (node (lf 3359079) (lf 7453232285785140805654) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p36805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4a6cfd2311b3e3692377c6cb0d92447c73746eb80a209ac05a87130dde1d1c38786eb0eca48aa91dc07705061b3436482450492092c0e691d0a4571b349159178a47320a43a35237825a378a91ac0d501a23582919c20b042635ba918c253049e3892917c8290df948b636586c9223e36128e3c0510426471a915c2e5070a0e3c14c5229a23e3952913c47b1cb1489602780b523b604d2911c0d90169488616891450695487e41d8784a43b031c1c6521b994e1b7465451e58eaa479414a4d9f849a367a90cc6cd0d0e19ec0d191a3062a0e3290bc8370e0d48568b98294a42713d42de5211a3e23b4a907d1f11b6948362f0918d8cde46343f9520b8daa34f23a2c06f00a2074c8fa822b0e8a482641b8754a3b347643a3520780a247d28f8c48923e1481605a808324071c3c41a8704a40301cc01f8098a3ff1b3c01f8041031d1bd605a86f50e3147f638980b4a3f706b48bb86cd07120e341c782e505321d94375870f0e8602d40fd814d1c1147e624285aaa3ef073412451f583a607da8f9c189038147c636591eca3df008c12451ed89fa16aa8bbc07522ed475e02791d6a3d7447c70b51e981da475a8f3c057000604b28f2c8370ecd478e020805ea3c3013c09651df808244328ebd1d7016947764148726a3b71c9c8ecc8290e25475e38a910b02591dae05a8717052e1bce379876aa3ab475470e819b1bb147560c981971bfd474e036806f1c1545b6039818922d91e0e3c191c1906a1c8a8ddc05722e302d48b886f8a353205439a4e7fa35235e410d8e7ea353086410b8d7ca31f1b34364918f238201cc8d482872356096c0ea8248a353390c8e091bb1cc246a410791d2a353390c73081cf00a2463c12586cd2352029c057819123563a4412d8283071a0e24172838f238946a68d491ab1d21474e8c18d92a353390c73081cf238201cc8c7824b0d9a1b24146825b05060924011919f1c3e01b48e991a923a1474e14191c100e646ec23a916b019606c476f51d184ce014436680b522ea1c4c1c786ef070a1d1c17281f4a39f0804172812ca32b46543a1516fa2de3b5a8e6c1930259472e1438314a39306048d351c7805e015a8e2c293223207d28e1c8350e8547068c791bfa35609828dec8370e6146ee8c786cd017202ec1c482a101ba09828c7d18b1cf646ac748918f049a390a8dcc4771dad46de37587b9092d46d636591b38d92447a8d8c0b5235f1cc48d6c8370e2146ae0d186cd04fa0e641c451a981b23b5a8c3d1870e2d469e36686cb234b01d40b651a38d9a068c1cb8388a343036c02f519f835245728cec0f30279466e39488150e9146660968057232f1c8c8cac8350df1464641b871ca31f46448ca83951d22068c4a486cd1c86082c730918f05ea0e328cad19112923a9c721821707323a428c9c6870ce60b728c8c1a30d9a0e248c7c949050e09f47308e910416390a8c6c83b1039462e36686c922fb01dc8be50f780f243da8c4c72b03a6461e0fa91858de61d2a8c1c03f00bd202641c8808a3030bdc09e517f8e9602d43798716a2ef1b343659176a2fb0a0c122517b80ea45da8bcc1d303e945de07d8170a2eb0a4c8b9c0b50eca45c641a870ea2df1b2c36480d905261d94375870f016a11dc8b4516d808a02628b5c6cb0d9211f48b4d11f1d9d459e55991658dba2ad28b1c6cd22c302e405d838ca2bf1b744bf515d8d9a1b2c8adc07502e1456624485aaa2af1a1433d83fb07fa12242814387891216f21c2c387018a0e128aac6cd0d920a2c32e9153818e0e223c0c695079e15c426d46f78dee1e028a2d1450f09454634a85230d8d453e0eb81d90d1d45360a581768edf20e43b7514b8d2e452a274c6a909d1452e15982dea2931acc34883370d8d451e34884a90a46045c26e477990761de28a2c83b0ed9450e25084c49043208433747db8e721f1e41787c68e6f1f6c41d8736a2831f8c3f8878ca27f1f0c89ec83b0fb544ee07282a8a27319bc3ef882f10411f3e41d87cea26f1b341ac835b0582090a3b8c82f0ee144d6153829f019544ce2518544a263008c01285daa25f07741428242a25b1a0c33a90d48f3f0a0c12046e98502090a253c4a1094e0efc009879f106a1ba2895c567088211a2894c509224f127c2615125802e00941f0512389fa13dc082512181c6017a032c42300c943761d590dca23f01e424183ab089d4476079811aa2370a5488cc743106a1d921aec6cd06b9445e05c80bd0b4d445624481af09fa168a3c8c8350f21444e05e9111818e070a887c3fb0d6a0fe2886c0e100c1442e40a8728a213120c883c3fb220b17d4881c5fd0d1d440615a82dca1ff030c01450fd8d6a120c1fd50fb89060fe287cc0790d92364487bc485089d43d6362853ca1e703840d081c0a1e3123406550ef8ada11ba876c67d0d12140a875c477093143a607090e78342070a872c0e100bd107e070841f00c11f9e41a87e6a1c703cc08e41cb8ada11ca0e2c1cb01720712870c6c90d9a31a286fc42100c5437603c8483088d436e6c285411b2143660d281c30b4b16dc36945a18b4a031c2d050d78d0a19dc86ac5750da5434e0ea82408c5b10a431647f590721fd2868c6850cee433e2b686d2a19b10a42a350cb8c12431a864c10302d512be25684af0051431e0ea8281041143162bd84a30a85103628684910819) (ReplayFast.packedGroup 6 0x19ba965d2530322013496792cb03e94b3e06380c5017e1b3c36586c90d9a099c1368e811cd2092494a80271b56113c757846f1d5a115456552cd824e031490c52cb8e961fb43959282a593486475a52298ed6049c343867b06c20c6491452c786ca2b1a962c20f1c814b0e2d6849aa54f069470e522985da47d41b289b2a3eb1b344cd476b824e067c06286cb0d0e19ec3648e092432069418c8e4f1cbe1dac9148e238d961b34953836306ce31823b5c1a51cbe47d406281272432393c343867b0632067c704806d0322031c05f804d0d961b243668e231c8a092412280270496113c72a854125820a8c72480d504d21daa960c6cb0d9a302c64a836b1895388e0d28e5f018a049c90c8e4f033e382436586c90d9a0d1c7118c4b245315049144e23833e382406281272432393c1a3826f034a397c8fa86870cf60c643668e231c920e6c72682e91335388e0cf8e0900da064402680d50ed6093471152bf809a083c0188056a57b0d1c1b652bba45e1da295cd17100b9494e06280bf0d921b340e681d324a54ade13782651d014ad606380c50d9211fc8f38edea3eb1b2c36491f4a56709dc73d52b19cd20ba473352af9d5a0ba474d52ad8db6193a955c0c7018a4aa636491e78bf619728ccc04d23ce1fb43a581f5001a00148cc51e7809a1c0439591e6a2d712048b551d9a3b207ea953c6cb0d9a30d41b28bfea54b02d41b88715254720543cb52a1a52a366294fc6cb0d9211f488f8df2a53b3a041768de6a4a347743994c4fa4a2313a3adc7ed0eb54a6694c8e1ea53706bc278813ea5330d1c73d47a390521e8a94bc0f323014a5603986c90d9a09641225293a40602d2948c711016946be1a380b5235e053a947ce63068e3a02946c07724d94a2e02680cf01020164944d22f0e114a0e076812ca4ff0d1c11452578af6350a922c27d07112716037822882db05b43ee8075033e45748e48023250d05b693f87dd22ee1df492b86870cf605b41898e2d23560874714416da4fe0c6c33986870fba01d436586cd033e05b40bf82e1248e3894364899512f649144e2527f8fba01d492b86730d961a1c36486cd24fe067c0b6915d239205fc01182e1250e2fdc0f18b86a4ff1b7492b87dd22ee01d43be80530ce61b2c34386c90d9a067c0b6915d239205fc01182e124fe4a0c0f19287170e2e14370833716a54a1e36486cd04c2097c942c27904914a0e3be86c917ee2fd419b92818dc22eb293fc6870cf60c4c8d58e7ea4db1b24366926ca4ef1b74522478790721e1a925c8150eb11f763ee8dbb249635ac939c04121c9492e9258e0d24ae0864703524b8fba36ec92a8d6b235649dc3be86870cf61b249258313066e49ca925d2770efa495c92582fb1c22086c703524b8d9229143be86870cf60c4419b924aa4ef46ac93b527d8f821e6c386527b8b0a291293bce130d921b3493b47dd8fba1b2452286e113b51bd637a87c0938b1b243668a45138a276c93cc365244149de52289c506ca276a93ad1ff234149b60ea828104911f763be926d066e1f72939d24b148949be4ca8a0f0212250a936c77d020e49b4708926f059e381a938c5ff040549be3648994a4db19cc343833305bd49ae13d8200a4d31dcc3a8c81b0ea149069208d5c935f12242d3477da4c61df436489af06d62912933c0b923c5498e36686c913891df636486cd138a1b243be89ae9a9f0a2c33047dda4ce1b24925477da4c6495c33986870efa0b7417087dd1a9e467c1ca8e071c1a082c3308e090516355e2fd82069a9f1a1c33982e124ae1b2c3668e131c5e01d407a816f22ba044c06280b900be35fc1078e4f17e317fc10347dd86821b2419c89da8efb1df492b86c9063e26523c2c8390fb91df693386a70562495c36486dd17e20d2c3c28789107620bc3b6877d05a20bbc0f381f11a9e35443068d569a9f1b2430886171a9d2fc693386dd0d922fd435382b124ae1b241a58789105e1df417781f10c222fc2933c6c9148949963738d4aa4c71b24930c6e11489497e38b80b4a4bb384c8bb8dec8f8b20e43e2525b855e0b4a92cc2af0695495e3648962a4ab038c8f15253849239a2928c38f0d921b34929925121c147de02886c90d9a45e40fa91f71c15494e364925306c60dac65452538d9231141b28c10a4a30d9c601524f855e0b42926cead08fe3ae2923c0750d921b34923524b8dba290a924c1a90719491e1238245004603148ae5245844a0e6c8e48d9f1b4e490e1288e28a4831b8c6a5523d833e47228fdc6e51ab945de0d39176a2db01d436586cd22d9468e03a86cb0d9a00b40178dab1b9645b607a818502dd436e158836b0695292606e916c8e3b1c7441b86fa9103382c3128e168b0f48ac8d192410b0e2204726820b1c59220610882171c4521fe86d8d6a8b0f462c0d1867b0d0e0a2c366838d2346490418a917723a648f41c4838f0d961b2455a8aa11556220443f92430cba032c2f680cd037206fc8fd8a490b4e161c0a58e1ca48711d4243848d029a45d406c8ed31d8e150470c414d829a162470e524185161b242fd923f8916197291ec26504ce3912918c48d0b4d47d623e9228a3a3036c900519f81ea467a8c0c1ad2301446e145826700a21b240e991d108ea19742f6911b23e9468e915828b234548861579220a4570a3433051ad816a46b43aa4753906a)) (q (ReplayFast.packedGroup 6 0x20a440a87270e8e1e5c5f892e9071a0e241729313261a3952989c04d22f208541098e9b072a3a125f8c5411d9e09c40cb83470db60dcc1728bf124270d1c0cb82710db60dcc172836f071e15043678e5505da4bcc0a1921303914c2606193030a823b3c8b5819700da1dac02686c90d9a49b41248e550046073413a8e35016a083c38988290e8e07d4172813d071a4bcc1768eaca6071b2c364911f26123b34036804d1da6035c23b930304c609fc144828b1d1e397c75a8213032a4c1a987c213261d4c463649300a61f44648bc530d860e4a0c97952a1809a49b472f827325423902985c0d5019e369a984d30305164ba4981828904fe098c2a0819700da1b2c364911f26114a7e94f80b4a61301347638e851caa035c23c8213260f02d438788350eca4c161c98298a6071b2424593018bf21972972c24d0b0d4b6e8d58e8ea30f461c05a52b581ba032a950c0b5041e00c494fc713245e016a3b5c19f253e035c70c876b018e031436586c90d9a068c0d291b525424aa495a92db1d6a3b3476f834714c54b6e95a92a1236a068c36586c90d9a4b6c62f8c6126021b6c9725301818a031c3b5929f01ae4aa476b52ff89ca04ba96dc1a3253e035c95a83471d5d4ad63b5929f01ae4ac69468e70a5434a7c06b91b51d8e150494f80d7034a3b4a94fc76b018e031436586c9253e447c95492daa53f4a840cf876b251a474c0c880c7018a013494f81a10346069497692b5016a1c4438a8837102a1cc43aa87ad0f2e1fa495486c90d96447c95892f925ea03b40aa834725fb3ad497dcac71d594be670192f91d714ac63658e691bc639dc73d86db0b1a1b9c1b88c9507364ac297cc0ed068e055297bc00700b14bd66f68df3258a4b4238cc71901694a7e0cf876b251a474c0c880c7018a013436586c90346069497492ed25ce4ad405a87150e2e20543f68797102e4a7c88f92f1068e4b2c76686db06e60b9410385ed0c9d4b2e1a386c90d9a4b2a979cdff0a8237ca978cedf0a8245a2977ce0308fe37ca975d28d25524baa976d2ed04de09c49548eb8a5db4a3473492a925654bae377847f1cf54b8e95992e2a56b031c06286cb0d924aa48b592b523ed45a636586c922d14ba636586c91d6a447c2a08eaca5cf1bbc2a08e76a5cb189475652e39cd209c475c52e18db60dca96fc4d70a794b7610382a905ca0e3c1b652db8ed64a340cf92d982da4b4e4408e1ea5a3189421a52b384de4aca966d22f0f794b2e31286d718d14b161378347001e00440aa842d04594aae3708d3ca54f093473452a58e1e02d2950c661253f4aac3b55253a56e09a4734476b83421daa914c6cb0d9211f48f552198cbe3832905d20b04ea09dc727520b9cc209cc75c51f7a23e3b328bfc24b0529305637c92d294c7189462f476b834a1dac0cf8191018a02fc02686c90d9a37646f08dff00da298c94f8c151bc609240138ddd041e45fc701827523ee38a406a80cf2542379a8fbc0c70cf61a142f691f588020fec8c4c4170a0545fe3b5819f1bb206946ff80c70d9203146f08ddd041e4a7c531806d0322013432e85ed231238a413992191bd938a68bf81f6982b1dac0d28dff253e3784531819f1bb201b40c880c7018a0134364826d182a380c32e85ed1c5207dc3a587ed0e2e02d48c4c0d71bed38a6109865f1bcd30563b581a51bfe067c6ec86cb0d9246d46f98541158f18949054a63818a02fc36486cd039a074c1248de28ed71a1c33d81270ed648a4929836105da0c645318c15158e38a406781a505da09cc0c880c5009a47d47478db5252a4a0c8c48e76a3eb03b41768273018a02fc02686c90d9a47d41a3916f03ea07340e782491c4945be0c886cb0e961d1c3f688290e561e5409a83710afe161496081b7185d38a61768a6304e606448cc4ac78ed648a492982ed024e1a1c33d83610632298c60a8273009a0354714916f034a3b7c03682730d9a47dc73b8347158d47de0c880c7018a02fc36586c90d9a092412280270496113c8ba847f1d9945be026827305da298c06a8e29182a01b40cf8191018a02fc8fa916f0db61204952516f8d921b348b7929904960912714c0c7018a1b2432e85ed223207ea60ac273033e064406280bf254e47dc3a18747106a20a43b2879506e21b6c70f865f1c1a035414c4a63833e083c703820f0426085417681a5258a47d47148e2d07364b0460a814b0afa298c0da8c0ca4a71dac96692532593083c7175253833e4b34709876b024e1a1c33d8319018a0694964922925960bac74a9253033e4b4470952d78c4a39a2968c6cb0d92447c756854115c1494e0cf8e1300da494c0c880c5017e013436486cd07364a7406a826725a23ae424091750496091473492d5849a38ba968c267018e0314364865d0bda07dc88cd119053148a6093819f018a48a40d292d12432384a968d2290ed6049c06292d1041e486471752d1818a049c91492c90ed6031c05f86cf0d961a1c33d86c90d9a4b3418c92cb25a2099c136929d1cd2092494a80271b56113c757846f1d5a11542a08af4a5a3494c076806d0322031c02686cb0d923abc06b8479016a1c3c3888713106a20dc41486f90dda1cc43d6874703ee17b488f8ead0a8205440b992d1073e001c969c3fb0806016a968c0b9017e0134009842f005600b4228809b1b554b3e41c881f903e) (q (ReplayFast.packedGroup 6 0x48ea926c19508ea397c2d98e60a4271b24365911f0e2a20543f48711106e1eb40ca84750292377491d92130b671b6c2d9858ca427065423a80c3029201b4909523b8e2220dc3d68731032a11d405e80c3029201b48b492db085e0d1c228845308aa054c7628db702e6011c04d5213a5423b349688e768b231b6c2c84ddd8e1e20d437c8ddca3cf0e6c0e04ddd809a4bda375c023027d05266ee92130d924c740a486eb26520a1c8f386608dd74ae46ee930882934ae40a48579265a4934995806d0ed61b2c3648e591d1237dc109911f03263b1c23f86eb247639c2995d1ab249b4cb43228ddd0d961b24995911f24994cb698e8ddd182a4c94994cddd1d5e4ae698e92b92636198495c827b2356377498e92b92636305423d92ed26514ae66ee92b9182a11ec99591ab0cc14cae905932982921b2c3b5931d0b5613946ee806d009a4c9e8f88ded01da064c980c0b523b604ba95cd31d0d924ae41319300a573377498e865f0d961b2499292b9223e11dc75653258d920a2c98052b982921b2c3b5931d0b563774036804d1c9e3a0410991f109de37b4759819308164ae2991c6cb0d924c8603c844ea63b12240a44ddd82921dac6ee80cd01aa033c06b8e89252a0d1c6d8807309124c5c8da931ca63f0bb43128c02a63b0d842bc86870cf61b243668ec7242237dc72c831905da197c60186251dad4c5e13d80caa52b36c40a68e70a3671b2423d929522d1377636591b31bb9498e2038494a2ff01e436586c9089e0e94225827b0196037c0e54ddd9bba0d1c0ca814900da1dac02686cb22fe11d42d584e524c647c46f980ed025e1ca440a8759262e4c6c767847b1d8d4c5e6f9826f06c21a1c33d86cd1caa0c640e982ed045a30148cc864904263b3c32f8e84a4c737748bf83470856498a8bfcddd04de06540a4806d0ed6013436580b50e2620a43939317259647c4244917f1be54c5e6ee826f00da065402680b50e2620a439381490ed61b2c24485ab09ca4c1498d92ff262e0e4c8f88df2a6371b2494a53058d961dac24485ab09ca0134982931981da04ba98bc6cb02921dac24485a70b5a16ac2728ddd04de01b40ca804d016a1c4c41487270e2220dc3aa870f106a1ee41a3857925fe074c1168429072643ac6fbd2111bed4c168f88e02872706540368392a373123476b4ddda36a46e46ee847b08fe3b1a6eed1b904ee06540a4806d0ed6013436580b50e2620a43938ddd251a47c4244917f1bc537768dc814926064c5c0a4819504ee01b402680b50e2620a43938ddd25ff1dac02686cb23e212246f0917f8b5603b497f4ddd80ee09dc02680b50e2620a4393870f106a1d941b0876b0d961b243669319019216ac27291f109de4c6c1098ddd22fe091a6eec71310521d1c38788350df2013401381cd03ee07d42f682ed22ae37742019304a637013494e81331bcd4c6603b876b0d921b34122826109124ad298bc07702921dac13c931589124c4e07280caa60709dc03681950ed61b2c72291f109124c0c6f151b9829247a476791b91cf601dc9368e6106c2482c0ca806d0ed61b2c8f884891c064c0e2d580ed05da139491252db8e2620a43a38e7b00ee49b4730836124161dac02686c90d9a390c13c820f039e09240fa802305ca0bb409e8e02a3d31b2424691e9252b0a248f351e98ed612340ca865f1c8247c42138e451cc6378c10991d585da4662720c26904e639223a1c6cb091a16ac272819500da47c42138e450726378a213c6c9050a4c021c9c0ed05da48920a4c6c90d96447c1c9814901ae3b4a0a6c2792529052698183931dbe3b3423f806d028e1dac02686cd02923ad42138e7704e218940a68e5f050e0e34172830723aa47a4979414da6060e4c76f84271cee01b40a386c90d9a46ac7478213164a1bac0a68ada884f1dac02686c90d9a01dc93682832316397c124838d0712092c13a81cd05ca0e3c720820f03ea1d0c41a876505264b6a0a4d30307263b7c0a4928d259639da0a4d30307263b7c23f806d032a013413b80b50e2220dc3aa8e5f029239dc312834703a608b20a4c3931cbe4c0c76f847f00da06540268277016a0524747821304ee4c1a0a4c0770e2220dc376870f106a1c141c9806d009a1b243668279252a09141248db5049607340168bf10102109c0a48012a61b4a0c6fb5309a3563aba982c03100b5484e06a80d71d5e46ac7444eb9874a037c2394e358b5a072260ad18f1d710e4e36486cb223e0e4a5f8c02d01091e5e05a87170fda205c3274393a6061504767916b032e01b43b5804d1d8e035c1c98263016a1c5440a879717e239bc60a8ead050e09f472a8e8504261baa60ac0bb182a09ec3304c158a82484c7674bf1a2d601b40cb8ec701ae013413180b50e1e20d43b280c1050649b413c8ead1caa3a1410993048727150476380d726063b3c8b5819700da1dac02686cd17e230547378271016a1c4c38a8829102a1c9c3a38797072638d4756838d05ca4c3271acecf0d9a0d1c36d88cb01960394330439384e21dac3668e5507263ab41c6838905ca4c4a1c9c271032e1b341a386db11960dbc06580e507263a1260ac04d0d921b3403b926d0492395401381cd04ea38d405a820f00621c3c71488350bda30525f8c5411d8e035c9818ecf22d6065c036876b009a1b3405e93091cde09c405a87130e2a) (ReplayFast.packedGroup 6 0x1b341c682e507120e3c02686c91ce201dc936918b0492396412581cd0426099c8e245b381de1924036804d0b1a054c2d9928d24a602d438888370eaa1cc49588eaf01de0524036834702aa0034114824d1c7116ce2d988c582a61982324c1951d5d16ce324858d01de052436586cd1cb216cc75746498b1a03bc36486cd1cb239c4757827300ee0a141248245032a073412586488b1b03bc0a98e8881df05243b586cb0d0e19ec36486cd01de11d423d84770b1a45a48d99325223e47c47568e5523d20c646f9881f868e0bb45ff45b3842616ca077c15301de1982324c06d009a02d438988290e8e0524109917503ea0b9471140ef81de189e245932481df03bc078c48b263503be3b586cb091603bc0ca81931d6503be313848b00da01340778e4f084e084c1338e6925aa4852077c6270c8a0524036804d0d961b243668269016a1c4441b87310c920d1c62f8c6102aa03c407785f918ba171c35185ef259e2002324c62704d2122c21386490bf2100c20383fb074639aa313c64502a60524036804d0d961b243668e81032a447c24584271d0a4c6c731928f1c82317c63085f9016a189c62e87110d4620dc2f787311002055441c80f101de207a324c06d009a02d438988290e8e1c4441b87310e1e20d43b286f902923914734821300b6000c002815503ea0d8c14c45b3868e2b620a9c76b02a64a3413d85b308ea192497592a922d6231460a847f1db523168b581490ed61b2c36688c514c53b6e3658ed31d8e45fc2d3464988ea11ec23b931b22d116ce2d98649032a4c22324c5b302a609ec946806d0ed601343668649071a0b9418391e72552463c76d8e70a3cf01b40268e711dae3b6e13880b50e2620a4393804d261919262d9815304f64a340a4806d009a479c95492ed016a1c4c41487271d5e3b6c73886cb0d9a19228f3c489091639c476b8eaf14c6476636586cd068e1b6c6304ed789163b5a324c34718c21b6c76b45b38ed61b2c2d98649032a064c8d58eb39cea47b46f64649a35616cc0a9827b029201b43b5804d0d961b2497680b50e2620a43938eb326363b6c60a8eb5223e4c543248eac9db709ec94681490ed61b2c3668a630b563b6c462c347118a4c5276dc4e5009a13f498c8de294c71b2c36486cd1cee3b7c88f834714c63b32759c153251a052436586c90cbe3acc7348c15223e4bea759c5b302a609ec9468149028e1dac36586cd01ca032c462890f0db64a622d9d1ab0b66122473a45b382a64a3432f81490d961b242d98e69182a447c24492fc8b67054c946865f25c601b402680b50e2a20543f481490d961b24366923b0b663acc1a38c5f18c2191c2ff8c5c9d67122473b4e75832a065c75a4153a356054a6eed1d901691bae13691788c931b2c364807725ae24220a9c1531d5e054c0a4876b0d961a1c33d86c90dd6377432f911f23e20c649778ed7244e0bb461a86491861377636586c90cbe45ac76f847f23ed1bae0ca815300da013432f920b016a1c3c41a86f91cb24afc71c41539bba1bac0a9806d0ed6013436584890b56197c272920b264d1eb641b87ac8dd71bac6eec47b08ee197c8b446eb832a054c0a4806d0ed6013436586c90dd616ac272865f241602d43888713106e20a439887550f5a1c9c98292ff223e47c41c992f526060394667c07704f2032a38bc07908951bae2448153829201b402686cb0d921bac2c681531d6a393c0cb911f1d5a197c9058c15016a1c3c3888713106a20dc41486f90f5a1c9c950839f001e484c201840b07f23acc27284f5025e37b22c6c6cb0d9211e423b91f682a71bac0a4876b0d961b3432f920b02a6397c73086db18c2243c1a38e4504f24c4a0a9c6c90d96447c0368195009a02d438888370f5a052436681530816163438b834718c2333c0ca806d02921c4441b8731068e0554073876b25f23b7427a813e8e2f1c5440a87e90e2220dc3d68195029201b476d92da8b1b100c0368195009a02d438988290e8e1c4441b873102921b2c1cf800f00220fec0aa85ed03fa0dac51541538d921b2c88f8711106e1eb4398870f106a1be40ca814900da01343668ddd0b1a0d1c630815302aa05cc001805b042a1c5c667d2d124991c5e3b591e71d4d163636486cb223e1c5440a87e90e2220dc3d68195029201b43b592db0e2e1b6c2c68ccf0b5e4ae43778e75085e10442298e6aa3cf03948f352b984f24ae2962c04d016a1c3c41a86f900b6001471452b98d921b3403b8245158f0a9406546eb829201b402686cb0d92030c06484750dd63ad40cb911f09163ab49058c15016a1c3c3888835106e1c143d692a1000e4ae45638e68a5731b24366814d048a36ac125845501094a86968842f1cd211540a68daaa427013400392c900b51bae23a814900da013436586c90d9a0654245920b016a1c4438a8837102a1eb43f4911f242648ec3758edb068e4b44630924d8db63b3276dc6cf0d961c5c36d858d092210bc67586ef029a11ba38bcecd1cee10bc0a684551b691bae0268149091611d40368195241602d491d876b0e2220dc3988715102a1fa492692130816100c38b87ed102e1c4c4148747073e003c0088155068e1bac27283fd0bda07f41b5864e8dd7065423a80c901861b2436683930b2237fc73b8edb049213d4375523b8e2220dc3aa8731032a01b48b492db258a)))) (q (q (ReplayFast.packedGroup 6 0x301460186db0c8e3b340fe84890b561d2c272842b8fda1cac09a402b8d0e19ec18c812d068e317c071802b1b720bb49658e0280fb01f45318e3923b20e6c391407d8a824bcc1768e5e80570d1c36586c90d9a22b44578bff180610ac2a086490c4a10b40768e611dbe12240e985ab09ca0e4c09a87290e4e205441486f10eb21ccc0098229029e00ac03e824b02e602646db4db9a596398262fc0ef0d921b346b98d69263e364a4dec65f0ed61a1c33d8427063204b43658e691cde39146f18e7b05da11fc40f84890b5613941c980ef1aea038c3678e7101a6369401f89bd21be11a24dec03f00e6038c93a809a903f1b2c73b92e70e271b6c61a46ef8d0e19ec18c80ef0d961b346b98d691afe21fc40f4427884e197c3b587130dde16ce2d990f28ddf1a1c33d86ee8fbb47fc02f476ba5a61f72391ce6105ce3a9a389c0ef0d961b243668d7f1b0a364c1a3862518be47c443f46ef87360c44313c44b027916ce8ff90e48897005c87244278cbe109c8f88e76884f39bc73d8e0b1cd21b2c36d8541145501a6021806882db00fc8d0412d825a09bc1368e4e825b26f473440ef825a198431380ee825b46ac077c6cb0d92109c22580ef084e497470986cb0d9a01d43b5817101ce008c09685b302da01c43778e4f251a39a42278625182a0a24391871303363ad4462c48d26351c4e026871301691c8e23a931a8e27013438988290e4e473a377c07101de109c70986cb0d9a01d43b5817101ea372c8d38173025a16cc8d18e81238e1bec41b87071d5e47246d584550105109e36486cb223e109a324cedb1c0517ee7428e630c4a3a42213c427025a1982213c48b2636122c09680ef0ed61b2c36685fb00ea45dc8d3817102e603d49888285084e02b40cc819d02a6379c6dc8de30b5613bc01791c91bf636646fb824f08164a2a213c12d091617ec03a91770ed616cc36586cd02e203d4988828501ce390402686490b5613943778e451bc23954037812f0e461ca441a88150df21c5421380b48ddf122c365876b0c9216ac27285a7025a17ec03a9177234e16cc366817126220a140738e410dde084c8e481bd04ba367c440caa315420d9455a46ef9d0a4a746f38071244a11dc7444427825a11dc2134649825a122c2fd807522ee1dac36586cd02e200942fc867b0d0a47d22fdce4101de1dac3658e0d1c2e382406a82130bf616ac27e8dd9033247522fdc0ef00e2383410980d5009a054c70e9229260d16ce3b591c9261516362fd8202889f4adc9298e62884f16cc72c8dd3238e3a22096c0ef02da1b2c364865f025a305421386250897447c7564427825a109c13c8e68825b197c3b586cf0d961b242c6812d251a09ec462864900f2112c2278eb9262d04b636586c9223e197c905858d01de05b43b5804d0d961a1c33d86cd1bfe01d48bb91a702e2231418c8173004a039c07a82790dde16ac2728881025a189472a8df31b9e074c27782ed005e3b2c09887230e5220d440a871b0e92042c0fe84c10bda1cc475e412da2ee39bc6f1819902592206365876b0b5601347018dd71cf639840cc82ed005e074c277911b1dba1c8c3948835102a1c6c3a4810b03fa13042f68ec50e63104c1fd46ef84f21b348bb80ef02da054c440812d0dde1cc472a8df30db60bb46028227053a2cfa096c6cb0d9a01d43b5817101ce45dc077816d009a01c423f86251c8a378c176812d0e52205438a80b5019e47246d2488181de054c36586cd00ea1dac0b880e722ee013473d8edf223601bc8b58729102a1c5444080b49bff1dac95c86489103033c6ff464981de4b622c6c0ef02da1b2c36488810b1a4a3476b8e710c4a19222c6c0ef11023acc0a980c90186197c3b586cb0d921b349058e1922ee05c401180e70492447c2d9858c9d67032406180ef02da1dac36586c90d9a46e42428e191d8e05c43128023049239c2440c0c90186197c077876b0d961b3424481531d664a34959888122d305c401192709d6703bc24481530cbe482c06b80c901861dac36586c90d9a22048bb81710046039c124911f0b1b11d4077816d009a163403780b50e2620a4393911b0c4a39547598df2a23701347018eb31cc1163623a80c9018601342c68e451bc601c417680b523b648da440c0d708ea032406180ef02da013436586c90d9a387c88f88811c2e053412280711c0e366c12580b50062115490180849db718946f14eb385da04b26ffd1c91b6d26f61398e44918b01d498945b381de1dac06780d71b62472470c442781de1dac36586c90d9a384c7348075084d1636077876b0d961b243668e171cde109e8f7817082a706640ce8dff22ee38720a4c0b5236e1c3a077c0ef01aa035c74491ab01de035c06780d51d123abc94a834702921b2c36689bc81df23140a980ef0b1a109c2d986c908ea02c40a4806d0d961b34744931b1cb2084c88d8ad9044e2c522d9c5b31d11109e46284270b1a11d407781490ed61b2c343867b0d921b34757931b068e396488f8ec708fa37dc90882ed06322ffa71cce232581109e21388c48e631b2c36491f68c93447c76344278b1a109c73486ef08fa47a473b442788ea109a2c6c1530b1a19822d9ce71050619222c6c0ef0b1a03c472c458d8b1a1cc4132876b0b661b34145838d05ca0e241c78c61809a4c3a398c5b30516163407786498ed6) (ReplayFast.packedGroup 6 0x1d563668ea71c060e441748bfa8e970a24343867b0626355a324ce9b255e19223a1c0e10d9e19cc343806700be01048ff82e1038a07041a18531089f06942de414d8e1e0384377834700564a340a9844f032a19cc34386cd071e0e74033805f04b60064020803f23fe0b843a1874b05ca4af43c98837029a3a146e78dad1b3e05d4529414da5963a4472181d102991d2e19f861504091d0e387802b01c2017c394c0190e4d1c3e377834702a600ac94680ef0d961b346bc86610e1e1ca456c8c4b0522096c5a2472981de231443f470f80561c9c00c928d0e1e037403980ef1af21b2c36682891ade096c1268099168a06cc878887e8e4f0a242c6470f81de35e46c286cf0d961b24366825d1ac2093c5a48b4508de1c9a377c15300564a340778d7501c239bc73186cf00be096c020803f23fe010c6e08da51b3e39ac213c47102ea115c52a41538056197c0a984270bf7039413d91210032080c3098066884f03bc6c292cb1b25054e072802b251a03bc6ba918300564a34072827b02a600ac9468da501de35d473786cf0ce61a1c1cd8e671c4a0b74890804123fe010c6e08e6b08e205d4167845714b9054e12f82a880fb06840654061a35a08b2015c02b00fa385c0a980610ed603bc2fd8d6a80c3383470c80ef1ad60384704805100e2384c720842700c21c8c0cc8dd90fba43ca030ce1901b211dc0d280ef1ad61c3c41a87b900c1109e36581a5091a169c7068e1901b211dc0778d6b01c201440388e13071e06f4703820b084e06648f88dd8884f03bc6b591750dde092c9008d9a82a701f470b80710056384c7048e4102a638340778d6b0d9a17ec7038e0b04b6082c126888082a7384c0a98e0d00a2387491480ef1ad60e3c703820b0dde05b46cd407d805601f475686611c9e3a0439481a51d5e38bc246806d0e86064c21347438416073c06c847704ce014436487231c521c3c2f688350cba1d9414292a705291ca67278eb50a823a040778d7f1c5e082c2fd8e811c5e1b2c734825b049a2aaa38ac2850cb9018607081c1039247fc2d680608e271b2436683470e2501860308403093517ee07080770d921b342fd805e8ddf094c06891748bf7006401f9287048d08a636486cd0bf64a3c627407d805601f4330414d868e01b43aa92cb0452093c6db407d8dde00ac364807d00ee0a1436682450492098406e81cd1c821a1c33d80c70342197418c85ed029a1c540d281a101de35cc43f8d91246635a40288e2303ee03b4176916e8ddf00ac364807d00ee0a14366824504c20374215c48b0195053600c80ef016a35e203ec1950d0e19ec364807d018a031c32e85ed029a395473781a1034a0c646f9842b1d990536364807d018e031432e80b9034206940a687290e2a1bba394c0b901de1c546ba414d8056053238ac03f016b184c031407d805639040ca806d01de01f46c28e551cde01440e9834702da02d2324c39117f502d67378e8501de361436786cd04ba36b412780d104521d5441b8711016a3b1c2378b43091e11645a084151d790e4e38a80b480fb00ac03e83931c8a0d1c0b68e491c8a396436786cd04ba11bc6d08455049e2d0a1c9c02b00fa19240b683928e4711dc9114393891a1b2c2d584e50af2390436786c90d9a09742378723068e0e4c7448db1049e2d245a2872788522d0a1c9c4770e4e369c06c8393241e3662393c3470d9a11545a1824f24851c8e7208e631b4a39c406884770e8519260b6814d8d9e1b2c366825d08de05341a387230c923a24769824f0a822d12391c25d0d961b346d38db50a82367c5a246498d961b3422a8b4318ae093c2a08e8e829b09743658e631b4a39dc738854108aa367c5b0407d9c82065403680ef1ae636246ba8d7900a2036423b834703a602d438888370eaa08a41268d6e80571b24366802b017e03140c8807d1c26385c704807100a209cc324876b1c3e0534122847f1c0e366c12580370e4610b40698e188e47115470c4649851a486203ec02b018a02fc07786c90d9a01f46bf86490e4e39a2324c02b00fa393c756865f182a18940d086870cf60c640d28ded01de35fc33986cb0d0e1b249748c3105d63a541cd926705c20cea03ec02b018a02fc07786870cf61b24366865f00fa361472a8649063237cc17687230e4e39ba391cecf0d9a0d1c60286db034a3b3203ec02b034a01f2389c625189d01f6343867b0c920c6432f802b018a02fc36486cd00fa092439180ef0d9635cc6b48d9310fe3644176871280fb1d2c1a3807d0e511d2e73d8e451bc60bb440f47298d961b243668c0317fe1894978442b85da03b413980510d961b341a381d317fe30140fe858508561d2a324c1a1005700ac07787291ad500ae01580ef0e5235fa015c06d0cbe1b3401586c900ee09e4122824b029a065439480ef0c923612394c02b00ee1b3436482790e4f1c8c124464981de364c23f8d7300a21922391c0e30032017a324c0ef1ae636246b78d6104e600dc22a80d3085b4a4c042402b8056197c3b58195032639d4213d1f11bd900ae8e980ef0d0e19ec21383190cbe1dac4de802b1afe3ab47278c151bda038c312842d05d63a54071839b0fba0702216c0ef1afe1b2c36486cd180630c40a587dd14dd04b620d806280571a1c33d8319025a1b2c36486cd068e00ac72a8df31d9e01440e980ed05da)) (q (ReplayFast.packedGroup 6 0x181e01280f701f21004300c6010c0e1a3a722c39b01ca0624022809b1b6e390e2b88e418d2a1b4a71cc073031d38be2b986d285ff0bcc17f8e29875e0eb43474e2580de09bc8d7406180de09bc1a380609c4715b42344e1fa32a07da389c2ed0e26466c0fa4e1d849637fa70cc27d055137fe13e80e51bfd384e0e792bf232a07d2706c2b305b9382e20c80628e6b1cd412a4e0989121002703c3450719380e23d90af0bf21cc26ffc399055137ee00e813c9bef06b40654df38046046a6f6c02d080e116402c8de7a512020a6f1c40b00b2378638187c10935062e0c586d29bbb06bc09e4dd9802a43926ebc1ad04fa0e5417b83829b97372c1c44d6b84da074c037805123fa497c91c875b1ad5374e06281c09b9f09c48fe4dcb8716370615d835c9b730de40654da1836236826dbc11d024a03dc16e4db58a4212a43c04db18ca6032a6d5cbff07c9369e18583030d1d368614590f09b3f172c3204d9b89120fe26ccc17102a1364e01680569b230abc1a44d8d88b2020a6c4c57109b9361620983f89b0717e42004013825e442c0094d7f817602e41c44d7d87460f826bcc02707c535d6205805c9ae71a443694d6f8982042a6b5c1f5045a0b941a283829ad313942f684009acb0d140a74d61a45e016a6abc48b19230e8c1fd4c6185160e2a3e9c7d31045317e209910698af0d141c78382989f0e8c1f14c4b87460f9243fc87f0e0130c6172838a982b09940e891e50455300e0c686d297ff0ea41d3868e97e3065c3d547798ef21db241dc83b027d1bf637e805690ff1bcc14a483b8d720c4218bc025027d0c3e1878681062d20e624092ac885b01ac216483780a238a2253c0511bb9129625284a6906b099c630482fa1fa140a414c3ab22110dce0288372904f01bc93f482581ae498a410c07125a116462408590903701ac945481980d62fc23a2c26d0e89205e077887e902b1b2c87c405b809a016a02bc04d00ad0166026805880bb013402e414f80da053a0fac05103e902160358084845701bc115415180da05420aac06d02a902060358080886301c421841f980a207e20fec05103f907de02881f683f701440fd4135809e04d2097c04f025d04c602781308267013c099442f80e210ba219c0710865020e0358082845b01bc116443580e210d23fbc82f10411fc641787f68ebb20e43ae47d590521f523a0c8290e811c7e414871e8f5720d4952479d906a1eaa3c7c79d0f1d1dde3ce87768ec71e743b1473f8f3a1cfa3f1c7f10fc51f4e3f887d28f971fc43e547b78fe21eda3d4c7f10f511cf63f8873c901b206c40648039036200a3dac81b0f691e9e40d87a68ff3206c3fc46f190761bc2403c83b100d1ffe41d87fe8f371e6c40c47ef8f361fba3ecc79b0fb11f063cd87c08f4b1e6c3d247ed8fda205a3f4c8150fd11f5e40a87d68ddb20dc37647a1906e1e82337c8270cdd208e412866e903b208c33746f1903a19ba009c6f100251bb637680128dd701443754bfb81da013c8e64b618ae6451a5a4c6b122a12d1603b912e8dd301dc374479f80ee1e7a223c079088d028603980a0813b01cc04e42e18d2e0b82224c0790891113603c844c8c7b1b2431e424980ee0922120c0770481090e03b8242848b01dc1224b4380ee434a123c077048d0d66366835889bb1a5426e455b8d96156a320c6c90c811576365855c8abf1b2c2af45598d96156204dc073013502660398098813f01cc04f45eb8d2617aa271c69509c5137e34a84de89b71a5426d44e18d2a138231fc6c90c7d190e36486428c771b2431d42df8d2e0b7a171c69705c50b7634b82dc8d8f1a44363435f8d9a0d7a1adc6cd06b50d5e3668356968301d4864416b80ea05aa0b4c07502d105be03a816e8ac31b2c2b04ad9884a08a20a9c07702a529be077922c94c71a5c8804a5d875643ea20fc043083d29560778d9294a703bc6c849bd81de3632462c0ef1b1122be0778d84915b03bc6c1488181de35f240fc0ef1af11f760778d748f6303bc6b9479981de35ba3cac0ef1ad11dae0778d648ebf03bc6b0475581de35aa3a5c0ef1afd1d1e0d0919c8e87175c01446fd8dfa20a43b482988e6b1dcc397c81b0ebd1c8e0d0813c8c4f06843134713832a014417692828ddf01b43774711834a16e40e1470fa3ba1e52377c1550dde08b2383c5a70b5212c42af46efa4961cd2324c7ed0f3117ee175919886e709cc0ca834722f20dcc3a388290f2916ce2d98fff05d241ea2d9c2ed05ce403a213c79b0f6108a68d5802a82e320d4397414da5563242015c14d005601d407786cb0d9a067c0b8801721ca36146bf8071033e469c0bf8173239245dc0778d791ad248d46b08d6504d2013c0cc80350452020438388370e221c8c6c4422981de092c12792471ae905360a6827b005601d436586cd033e45a20a9c6c90d9a4a120a6c6cb0d9a00ac03a819f02e2005c07291770d0e19ec18c80ef029a017c6bf414d8d961b3403a819f02e2005c07291c9028e1df48bb805f01de1b3c3658d731b0a35a417689a7085211bc4d0402b80564a340a680f10ed505360a6802b02a63a040778d7f01c24a347348ead0d9e017c717825b008200fc8ff8043049a372c6d584271d51054e07785fb1afd0536377834702a600ac94686870cf61b34387814d0e8616cc189874b04521d5438986491be5) (q (ReplayFast.packedGroup 6 0x188e42488670c4621dc36e88a2911f14ac26d488d8bc2221e3fc877290ef01cc03b82a304b921d615682d28c47212443386230dba232a437c56b0a3e42ba311c84910ce37ec62f90271ef2188c43a886f002a0e6c1cb90e5110e052c7cb888c90eb21dc060801f0402092c05b801500ee40c4447903b042621d4785488f8182497243bc0c1003e080412580771bb221dc78b821924ba41b243bc0c100ee497481248758c32018a311cf79204e37ec424886718be030400f8201016e005403b8075112a188c4478875117621dc02f8f97120e052c95346238c46210a43bc077072e3c02311c07700f218fc03a81e52036410482288770c4617843fe87631f0f48ac12a48959ef2409c6fd884910ce317c06080bf00ee22547c386dd071a246c0f2903c9f0f007c00a80c1040202dc03b807506c23e1c0f288751176017c7cb890702963fc480f4f97817e02dc80e4f87802a197c8728f96912b1b7444a4f798182092c92e8f7890ef21dc2b192949ef301cc1cb8f79068e22967c388a4a03b158c0e14f799ef24072813c8491fe64122443c0c1003e080403b80751fea407c81390291e060bb44435049a51e0cfa812c20f04163c8a7cbc0c1003e080403b903120763c0478588878426221a7c3c251049a3e5a7bcc07300ea09441268f78914b3e1c12790489107220c0f181e9111d220e44181e51149408e03c807308dd3fde0f2929c9fe7030405f8079071a00aa783c07300ee01d40a5807f203a3de41268f7690ef4a6443b4c5f837a1b8c42f4849909206f462f4f01a07a3fdc17690309df7241436f890e9de7170c113862a98bf217c36f886c917322e436f88c29093030400f8201003a0ce41628dfb0186008400a811b1de620fc62f88491f920ce405b80bf108e212c421885b0296215c77d8f010a5a070a77dc843016e005402f80751df63fca780c0b7002a017c18d80c3017e01d47808f072046139c2d590249e0f0bb410792209e0301d478082ed072e3c1a62fc5230d2212a485790c90d9e317a7e4c07900ea15949544ef386723efc77988489f7f20fc423810910a93bce425801d002a0ce408d80c1003e080405b805f017e0e34421886d06d63efc779821307363f22957c4c5255b0b4c955c7770f994076039807700ea3dcc80d824f20394aa6255855ea54f3c0c107901e9fe30bb477dcefb041e3fc26fdc0bf1bf51e2e406878aa54b1fe42ef52a183ca469a94ec5c30bc14a660a58908a52b1b8c48852938f0e1dea947c6970da54a2e03c8075250b12c42af5283805a01649448818a4ff1ac43634b01850207541014af3808e0272576cb0115e60ee4576527583b60774347526d8d1e07741ae526780de099492f52638b7216a2398c3a30e614976072839b0551494e07691e4a4a31124990856722fd4936038847d0f55492e139819d23f949262d7858ea48706a41a98168a477039491bc1a3019548d6072922d834a032a914c48b07fd489e13c863b0485488e68b86e1190948662588edea427170c2f25211a3da032c03a835ca41f11542298f5aa417482c1a0520d8dc22672905c3850d9a068c0e481c1240715bc6b9520181ba3d7a8fbc02d08aa020a8edc0eb23b547d63048208829f064c076814ea3e3035c23b91e49adf00ec6b751ef8c4a19328f6c0770506032a8f4c63d223d1c7620484c10e3a01628f3c0e901da3d3238ec71d021547960279300a3b7064c0a79251025d47662e991d38d6e1a3a8e7c2a1239b023c12e51c984ca0744126822a828b13d40d380fb0289471e27791c589120ffa8b5c48322d546e60d4835305060e0a8dbc3530f3d46ce35983350d8d46be28f852507c146b61ba82bb06ad400683f82e92001469e2e085e0a347127c28384c4a3431ffc3f951958fea17828c7c5c12419461e2b586d2a30715ac26d517f8962156a092c0f502d1047e0928017023d45e62558780a2ef0a0c1c551758956136a8b7c52d221145ae1d583faa2d3177c8a8c7f110150fa636586d287bf0f7c00d83e8a28f011c23183a507c144be3bb82d0a2431a2c2f5511b8fc21ed422e51098aca12ac26e51018cd6177a87ec2b506b943ee3e287f50bbe19a426150f9877a11722a4c5850a9143ce25584e0a1e30ad417050d38d720c4a864c4a909bd42be25484dca1430f5c2f5508584720d72809c5050b79403e2e5863a9fff159c22085589f3315a476fc1610ab53b7603680711d5212843ef87c709893b6e14183889daf04542704ed38b9e3b3e2e680289d9b12ac2ac4ac7853a2b1a765c1bb036a032a763c11705c13b1639e817b821205ea75ec2390c793ae611c83569d6b1ed43f04eb38546198273bc2af069939c6038806f1d5d16ce73b85b31ce24212757c5c30c5d3ab636486d29d5312842a34ea785060d4c9244e9b80e64ad274ac5670abd3a461d1841107f13a3e023809a9d131c5c99083a50395168e06b80cf01aa3e622aac489033e13dc73585550376168a742d1c10e093a062e8863a9cf700fc04d4e778b66404a73ac0fb0e4539c617682eb214139be0d380fb02d139ae2aa8b409cd3038c733c04321bd398e0cc82ed23c1398625885630b26156272fc0f5033e05fc0b44e59874613f46cd4e5581a600e422c80849c9f05a48d281030ab130561268c149c8b039472291f29c9301b40288273032a461a3a1c5d90e85) (ReplayFast.packedGroup 6 0x4c2e29084daa61309ec103530785e20812982c68d0629482e1cb920aa6070e6c96c5301856a0d6297fc1b10b4d239e0e988e6a5fb0ef490952fb82120ef46e652f98ad613726adc6a90d3e1a946ad52f78d721adc1fe4aeb877a0eec57552f589ee4562979d19b02654bc60e7827303e939ee06d8e7aa1c7010487152ef8956156a976c1ab024910b6069847b08594bae3478bff25d31754014442f8742114c21752e786ba0e32972c5f912194b8e7658599027d1ba60ea86e8a5c3038478b51f3834203748f95031890a40c296dc5d7087e18ea80ec183203a05aa96cc0e50382072496bc56f0da54b5611c825aa5a719f433a86830d12453c13d8202a5a3011c04c52cb81c63c5a964c067221a02f4960c01b07f14af62b884e0a573060404d52b78c1a0f9295ac4a109853c060e78f00a567155c0b552b185ca46e2957c67f0d1a0c62954c8810da54a9e88483e0a533159c237529580de074c37652538ae642ba910c68909c1481e1298084a2d3162c3f7872ca25f114424c50fb839e07d2849c7cd0eee0b62001c0d50426099c3d591e50df2000c02b507183a620da836c1e920cb0b64824c8870bcd411e13692069c27083c7095045a47207da780c20b1e012b6697287dc915f2b6445750418d26435281ec6bf0de220aa81dc69721a940c62ab85a6a0534194107908ca04f1dbc16c50258ae242ba80fc6930da5406e220863aa02f025c2394ff18326494a7e4c5650da53e960f3924e9f4707a42f347d18fea1f427cbc5c10fa53e4e2e085de9f23159c9474f8f8f82125a0f9d2bf0df207cc3d54f818416083c7974f7f907e469a7bec2ad03ce17048d386ab23193dee3d083be9ef307f48cd81349eef13543694f758ad21b4a7b8d2ab24b53dbe109820f208d3dae89082dc9ecf047417147d38d521f4c2744f178846019a780c267106d3bee1248e1f85760d626b0c1cf04ea07da49fc57309b5249e24a89239ac21ef2472c03f11c9247e00d8021004e245e25784de8f5f11dc229842f077e1e8c3d74911a1fe0fea486c48b07f5242606380bd0391241605e80bb0cb9240e2318901874a111a47fc09921aa027247dc54102a923e60ce827725c123de0c980ed026923ce027819b24bd23c61cb835691df12cc476c3b30d1d23ae07b8019056e046a474c55721b9239e13681fc91cb036c03148e387ba17aa470c5250b7922f640687e09173201c3b648b78eee20cc35f48b5932224fc0848a0a9167080c00f80ca82f31cdc0bc48b180fe1f6a450c6cd0da52276254889b8d721a3a445c52f0f010b561dd84c90f921f343fc87770bca19ac16a4883877621ee2e185de8ccb199433392ae90e70ee42ef4871834647b2436c3bb21f521963db87fa90b7170c8b4862890af0ae408882e08fb705f43ed84c6909f011c050484ba0de41ec3129082908b170c2f0883fa25e1ff22d9c07300ee097a235ce1f00b50ba6425887108d60ba442281bd107e188c45a8dfb0b66052c03a80731e2e01fc424884e8b67188c43685b3044e219443986c710ae158c42d487380f201dc33e864090af216c03c80750b7215722d9c8b51bf6030405f8077071a41c480282eb21250ba623581bd10e23dd431188a110f621246fd80c1017e01e4039807700ea23cc03f82e9044e247c6cf88570b66243242bc91711e6030405f8073004200547e488ff07ce0e3449383bd06d63e8a174cdfb018202fc03980771f223dac174838d1f2511ae7ba846b10cd16ce0a58f671ef60ba41c68f7c88d721c43118dfb00e6008400a88b5116616cc45e8857117249fc45888bb0a0a11ac1f0888311f2239c48288ef09420edc26188730f8644f42a18455116e422417590a69107188c45c88bb116622f442b8021002a49fc23583e11106226c47188eb0922185c47d888b07722272441c623117222ec6fd8871116a22cc45e88570042005493f846b07c23fcc42288e511c2185c44183bd11d1239630b8883076e0eec47848838d22185c47288830317062c17148e5a0a63fec1759036918307942f348b99166240436f8902913b079482e48739ede3e741758f8e8b6722cc03c80730042005403a85790b663f24458855d11722274480887311ee159c30e83e111da239403f83b709223e922d9c5b31179215e5a48856917b02fc05b81c28b6722f446085750c4622d44388dfb018202fc03c838d0b66242477d842911de15f447a4909922224242be8922917b188c06080bf00f201dc31f865f117923063488ff30da522f61c6839c917714a493f48b980f201d42b4855c916f22dc7b884531edd22de22a8457202d11ae2ba846a90db0dac43648b58182007c100446b80f201cc45a841d08d522d603c80730042005430b83e508d522ce27280c300421844200487190e222e2458c0bf016e4a2c2b481c2912f187429a48719eea230431180c3004222dc46188710a5a1b1c357840090e306f4438814b112e01e40398021002a01dc03a88b3116a15b4458807f1eee089c45e8d9f11760f9c78048b5918606f443888b5112d230e293927e916b230c0a5853f018602fc0398075116a16ac2c28f8100fe408c45848b78c46030c05f807900ea22dc2b18e610aba157c33f92630d8d3dd636e886c9e2f3dec7b382eb1ee93c061de8f7e9bb30ef462fc823120f1f2c26148958aea11ba424c56d2045))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc2b1855b02ca3f9a3dbd35d0b631b7c3718d168a9f056c9de86cd0b621a446b993c30a9e154430b8a750f6e326253ac2a31952184438a8eb28f6f08942128ba7192e3abc405880f0f8e1edc5478ae315221b8453a4ae38c2204242128225192e3abc4058771046a373477d9013181a21d418f8ae2a0271b849b08c3c9df708d411882bb1df60e049c94dcd8766176a547c6e70dbe29f463c8109077a2a3a6a9c6df1a9116c62d886932786326c1518ca926c92fd618f8ae6951f13242da845a8b63056c9de85b123f60a8c6548449004a006c1d28123151e35446ae8bf519ea2a5c1de86df021237349e18d48951f1b8c36e8d4b1aa62fdc67b8a9925f64f0a2d8c231044a056c9de84250b62158c9e186770ab6051c0b28fe7175e2a3c9c0901315372a6c3708a7aa02704249e28c9f1d5e0ef440587c7202613229e2c1090dc235549caceaf10221cfc0bb538198ee1b8467c4fe780f20a8c6548fdd837e032a547c6dd0dca31e49c08ca08b6308d4118815b277a326c1518ca90892009400d83a502464f149e385b1021223be54d86df151d16c622483a51936089421285b11a8233b46a685c31d5e0ef44058fe50db21b547ee8fe7069e1c541a983b10d9a156c9ca86d118760ab435387f7093e348435a88ee8b631b7c6aa8cf91d5e0ef44058fe50f8e16c426453c797f21b7c5f453c5846a08c411284250dc61b745f58cef1522350c1de81091d5e373440588a10ee215449ab939518794f0e2b188a0a783079c8d353bf8922116a893c3bd224d4e061de9380a6570eac99553bd8ad24c9e0b0936aa39b185c64d415b82b601e421c8567264e0594450867906ae2b1c6a78ac7239a032a9ddc6e70dbe237a39bc7371d513b760848edc9f2f0abc2518f96a77316142a1532f80f200a408d932ea76f031c1c54d198afe346276bc57107b23b5a9afc80b0fe221ea64ac0f50235056e0ad911e9927325437086dd1925325664a86e51a7d486e90d86e126bd486e64386e51a2d47ee90d86e123f5326e64d8c9d8dc61b9436e8c9c9937326c37086e71a99326e65586df19354ed630e8cd4a7671b542a153b18dbe277a5d7cbaf267f1b9499f4baf97f21b845d753af8046009412480c926414e7606280c727394eb6012801b02414eae08382d2a7530f4480b53a7896600a29d2c6cd203d4e8e2b68d72a7431f2c3fd539f890e0a149cec249004e4c829cdc3132733069c07d816aa72f20b43b787c505a619b4262539586ea3bea9c9c6910d9a1a3c1ac86b307154e463b882d8a71f0ca418e8ad2a71b04244a3538b80520b0c9c4c4b50d1d44fe2508ea9227e130a9c0c5c32702177a9c3c6dd14f924c608489308e6f1cdc0bd5385833e05aa654c4870cc1056e0ad8ca8a1af0a84130415b82b6159c86b537d818a07220adc0790872025c0ad937ca707092413c8260992f325c37086e71a85325e65086df192d451673b9145249d4e068a8862ea6fb2b1c13050d7a1ae156a63fcc7f0dc21b9c6854c7f98fe1b7c6434c839a2a1b84641536f97a61b845d146318b8e191c3184ba7a6de2fac3708ba6a4cb19dc3694fdb877644a2654cfdb26f9326664c86e124c932666548c98a6ff14c42de47898f120ac43fb537d8ace4dae2ad867707d14d8618e887499531b7c6545357864221d29aac3db0bd53f6e9ab93549fb33f447ed86db1fb14d5e21c936b26ae05940e0808f26c14d5e21c8079037e4d5a9bdc7f710154de60cf81c0a6d74dac0cf8169004609246679346927b042449e5377a2a217829bac32118214dce190832d1299424e84984c8a6bf1b746425355a6be4dac9aa53718dba32829b7c6e70dbe2ec29b6c1d5050209229b5c0bb017209240118168a6d3144c28a8507198d4d9e289850713c94d9633082850c1a19729aac43926a94d8e2878a04a6ab01e49a9827926a94d7e9af843900f24d5c9b0c2a504c14d7e047933ca6bb342436e8d0aa6b71b7454853598dba2faa9abc23102ca032a9aac0790cc20a149a9c19f01954d460d480caa69f19b4169534d932e4d2e36e8998a69309249a3c2850cc14d160cf8168a6871a6c3508b9aa683144c28a8bbca67f1b745d8533d833e070a493c0d7124d38960ca8e2480c30654030533b81c2019a2fdc2150bf51ebe1d087aea673036414c524b80a2492a924c47924911c4e13987128c0f122c303483581aa20d280ec19f2039481e01b92069edf08547b7529580a24a5247dc19711f5227634a889c9b1b034c6c6523b84fa48ea931c1a524c5152625185489bdb034c6f6482784de209a410c47f104116460ce8590903700b440d488f8ad6223a994c56926514c1e0eb9306885f11dc2175031835640c2959c1ab2565405e2ba9016a66f068409f51f5851247d2630c1b118c148662b492189033033c40c481581de20528f5c06d0d921b2c03891eaa66b1b2c366816f004a1b248d280c7264206a40155333856a0d5a969c5f725a539ae0d58e6a968b18d45a24b4385022d0a7f9c6cd1fe54cc638b844909564cbe1d284e09dbf1c5c224802707623b7c123532d8032006c12180c908914cae2418448a65305842ae53278ab61a341ae532580da01bc73b531f817602f4121802708914c76246931b850a032a98cc0dd01394c5e24484ef1d214c560f48256a62314ac2de530f85760c42986c7f10bc1) (ReplayFast.packedGroup 6 0x136a9fdc48b07f144de06281b1226d4fe63499240a5d71b3401482c125d52d7e8d6837516bd4fde1d2844ca7eb011404c53f38d7a354a9ecc6cd27b1056e0ad911e9a3315f468c53cb83d24f2a9f8cd310dbe34fa9f7c0250036046a9f6c6b70baa1a3a9f5c5850afa34829f4c6e906ad4f9e2b8809307b211ca9f2c35d06b20a0c12153dd8d4222dc16853db83ce2aba567c321065a2b3a555c1e915554f6615d889ca793031c9e453c78d2a15c44504d1f8b0a347a3b8c68b06ad17963b887f105ae4f1c2f253d78dba29829e9c04907c54f3e35a868ea79302f40e053c7876a041c27053b5911a0b620adc15b0aca1a5445053b39a9a4f246a253958d221b3415d86b30d1d4e4697d8242a71f2a6c226537f8776220c483c9070ff52e8e1de8ba2a6ef0edc89f536183d2079c551415b82b6447a9aec6dd132d4d1e3718d4299670ef41dd8cb2a5f7173c2f552ad8942127c50a5261863e0b42920c6cd21a9424e9ac93c6a0271ecc22d4fe7877a3b169e987c90985354e92086dd1aa51fde36f8b6f167a2ddc25082ad0d4e170c40e87f7101a1f7c9d986289a2702f406482a8993f037404c4c858ada16f2640c2251d5d311e95684c89747042477d921294eb29d43fd4b79877a21ea5a6c1e715692a5e15d91ad06ea1acc19b86e9062129f63598337062129ee1de85de94f31dcc3fc91a685ab0ab435586f082b74cac2b393a505aa4cac2b3843902b64f345bc807924360e3c53c8a7b14fa2a5c36e81e9169a344a5bcc6cd1ae61eda5a6c079084a170c94e87f3100e18a432286610dba2de46424a97a7b2320253ed3d9169929ee9ec8ba294f301e42128bd31a2a2da46878c8716f207a42e193770cc129de15682d094bf0aec52bc6b706290b569958567274a4cac2b3843902b61b3403c82d5264e29ec53e8a77152e295c53c8a5e952f29ec9ec8fe694fb4cac2b382d5264e1b844a34a7ba79a23be9ad88ee94f307a453c8d73152d29e603c84250b864a743f988070c5219143308b7914f629f430893c914f12dee0728dd30551297e3668d7314bd29de9ec8a7696f306dc89a408d811a4bea16ad32b0ace10e40ad807927b6042416a9277193e2de40f48b7b279a159c62188a1055a19dc9ae82d696f7159c93093cd1aba329c36f91ad26ca4d1c6a44b5f8dd24c3a39cc11f1b790b560ad932b27b604242b3843900f21ce464f82d516be2dec0f48c470b7a14149eb84c9098a0ed424e866d08e6156c16b807b1d89311e2b393cd0b86042462386df279e30ea623c5c3279e311a5bdc6cd16f635cc9ec8b5496f71b346b98b7a96bf1b843738b5f03d2404c2de8505271e424a809c6e70dc20e3c0848c9b20261dcc3fc921307764ed25afc109167e2e245be936126fe1dd42de8b5f0f9614141dd84c885ab170c084842505aa4e540f4939127ba1acc44682d905ae0c6c33686c70a0a13149d085e0a7c7170c44653dd993616f428293d7099213141dd849f18de149464653d78f921f343fc873f27ba484a849c10905b2424c3ba83b50e7a11cc03d817ca72322848d683750ce208943748eaf261e202c18d9390a72b04243668d7316aa46b49b28225028e4e5216ac6e10dce4f5c0f493e127c64dfc2de850505aa0ca44b342d585aa27ca9f1c1e9163e0ca416c87730ff2484c95083bb1a8e184c66a53e18dc2291a9efc329164d4f5e5c48b7d26fe2ad42de8b5f0652079c28282d4993f159c21c807926ae4f346aa93d9193d4d5e3708a3a8e7304242b3843900f21b9436e86e327be1ce49eb81e926ad4dde32293770c514d5e2e18109111a4d5c16c832d15a54f5e2b38b3f11424d5c33b935d8eea156c39e935c8e73170c37186dd0dca10e403c93d703d24c3415d85c300f2109439c880b1d5e18a411286450cc248ec0bb814706bd4f5e5ab93d716f94f7e65093d91a854f760be83b500f611ca9edc567087201e49ed85670d9a35cc4cb53db8d7a1b743718baf17d64f6645081bf0cf206dc065913506ee19841428356a7af46b49b29347837e0594667934701954f56156831d03d20b4222ec45d10ca17929e9c7f910f54f461468a598c8a198252bc6cd14b2296c36f8dcd14ad20fe190883f25f92de63668b87170a1b7c6e68b7891db0ec44764b7b97121b7c5bd53cf855a223416b53cd8d2222829e5c1e715593b160a38ec50ee931fe06480bd18fd4f262e386470c514d663719358a78b1b745f753c396d21b7c5b253bd8dba2f4a9adc6e326b54e4e3bb82d6a70f33b436f8cf8a6eb121c0654d559aaa1b7c6a04bc3978e1b7c5e1536585760dd41ac535d828e05da97dc121031d37362b18d7298ff0aa46544a9b87660e942f5454f8bd618641f0415b8d9a056c9de854f153635cc2a8835b06ba0aec6e68c7f15c60e2a6e6c0b9018e112400d809b04bd2a6e2a78a9b15c6486a54dc15b0a9e2a6c57191fa95374ef454d477985de1de443a4a9b95c6326c5d793c30d2637340848a9b1fcf1b949c34dcd9b9a4e0497d86e1193e0ef47f381e715cd4bee6aa83bd1fce079c5934dcd8dca1b7463c8ca1077a37347f3d2fd1df71fec3fe87770f962a3c16b4dcd83ce2ba264cc32b26e931fe05d80c9053a112412e801b01352b8e151825a951f19b42634a758f9613222a7c15b0a9e2a3c34893c314ea31fa547c23124360a8c65484490762)) (q (ReplayFast.packedGroup 6 0x15cc26e4acf959e2642336c66d28010236366816109622dac04693e506ba1ae434b927499c7515c1684c298d6a1a3c2e9c5d325d130861e78468967b1b7451a47078d421c1a1edc3db0dba2cf2046c08d16d52cf659e8a3497870f24270408da82a058425892190ad20d649f2855f0b3e16741bf8019004e1124046921096d705845b5921896db4f7c6554b6b8b3e332a59ec6e307b70f6c51983db148b1b7c5234823a4fa1252405c3bd25fa4e8495a47f7a6be50f2383c2ad064240f236ac6ad18bd17962858a1688b7179451643db88b60f6c516845b07b6179636f8a3a88b71c1ca28845b14621c1c80985a128aa2a5c67d857308b61b342e1944702b6288c4c787f7093a19b42518b6b1a46338c0f484290bca202c31486d520c51fde3fb8c21167a30f4614842903d2161483147f78b860ab43fb88230fc6285c4fd8a3508524ee23fbc6a70d5a348a383c45b0e0e28c23d9d2ab098d1c1e1ed9455286250d4383845b152e18741ef8a23131e28244fd842920b607a43fb8b7c88b72f0ca289455178633ec36f8a970d9a404ca2389991456187452286df08b630946168c1d08523ad222dc5c30dbe0ab49868a03055a170c36f842909220ee489c845b16da1eca986c6df196e51646644b4d83d22d32809d45519f61c1c255943697871b7ca2a86cd28625174a23861d178628ac80986df26322912809c6df278634546708cbd03d2170c214849107724c348094bc38dbe2f4c5e18be4a8bb1b34a2dc5691ae551662149138a0b712841de842924261fcc89e85430af2056c1de842920b5515e4439212a8ab515437090c51469515686289d4a7d34e8490950c58dbe1b9c4ef4eb589220ee48628eb508b544e635684a322712b8663a8c8915c20ef424f8907920e4bf267dc2b5022e0ce416f47078d9a05842b48cfb243216742cf932b0e0d4c3e15d93e9261d50560119414a8a70eec62f545187b650d430e944e9557079c5554cfb82c233ec34693e5095615a4366944726f52db65b681e92619513e2b9944d8952148c9fe84dd2897012462747a98f521feaa24c523215d44e689c90c4969b2d3459c54478aea35caa22c3bb19c1510e2b993fca8831a943538b90a87f15f42bf8a14a81f503c18e8329129950f62e1862aa87707a412b9439253949b6366926d27c933ee2b481611f32157c6908cfaa8731d8c3fe543782c23a547cc84391a4216a2a1ac69124814fe60f2894aa6ef07a4422513f83e217c245ec8bd0c51351626393a110f533b60f48a7697670eec5d94c8188520ef495a913f0f92051c4068c8106b92e0e7d185df0b822e0a570cb4f03ca2b82669ce2908012dbe1de92b50b634e842f343dba8064fe42d8861707b61edc6a982b51a8a2dbc0a38619286628d436e8ced19a64da49bb54339a661b749f849af935e140a9bdc01900464deaa18c2b506720b72a12c34105bd4e1e0228120a633280c98c89f297871b7c5e18bf726322efa2d8c5b10c2e0f6a2d8d4030b62185c3db45b1a84a1b8c9fc8617270e4fc430c85b0a84b0ad49fc940302c22dba9dfd3bf13c54c7ea1289e89a8b0ad40b08a6306ba4f949808397263e348466581c91a8a02f42d4531f8ad2157476f931f018e07225b7c61916dd50be07f8140a85b12cc3475429884a0ed423454258a12285a9dfc50d14094ece08982e0a723112400d937b82423422930c2ad03c649828bbc2f506ad35260d18ccb86ba45dc1ac43db99960f6a6a2c4b10d725012665c56927492eee242844896df0d741ac828327210f6e30c909327f250a41ed86e327e22dbc2d8c4a10dbe1b8c6a98cdd0a260edc9df85b109852dbe371938687b750a49fc83db28062dbc61d8bbb1a6235241568ced08523534353860d1a8a4dec9d94b6fa84a332c6178b6f0a2e0ab435083210d7e20b43b782d103c62c42a12c4a10dba354c61e8cd5284a0ab43508517256a1f0c37885c70c1a351a98cc4a10852144c1db84910986116c2d8c7b50f910f6e9fc83db280616c464d8d5327e24e1c9b28429028e4da489f83b713e1342698c818e8b6316c468443dba7f2326c9b2814728521b746a986e31a66509467783db085244fa9c8d391048650ae00c802707c150a6a0187b6a6ef10a49bb51d38d2617248e95427844a01ec12b542599de0edc66a5341879617aa1edc51713d1024e2ba809307b611ca685cd0b0a3232f25ddcd31094234225dacbb5177a2fa42898bd0976b2eec9a0851917692eee5dd851717994da651989f10a26284289bc32912c92fd65fa898113060c944cb4d21817e44da67dc4850b5132fea088356997332e49b49419142132e665c8cbf1a4132e667d8d090a2232e265fc50b0a2e32faa05c9f30dba27c2609c075003e4f925fad40b18262fd2690ccd30a123482a11c53b09b55086a108be50af62f6aa10c57f0afa2f52a0fcbb1065e2b12a0ec35906b601dca08541b80ea01dc1ad54198a1e14644f25417816e02fc0e4541582ba4f92a09c9e90a22285aa08c2c1058600a271cc0751c7147c603891f0a81f267418f895098270cac18e89b097eb2fd4609540d943a10a44fb540b86420cac4ce540984f2090a9bdc5c726f5501e19089a8a80b1a4c36682c10b9e1a3aa01c57327494efe67c8cdd08524efa9d5c49d0cda4eac270540183c60b429ffc5cf0b9224429fec4a90a46) (q (ReplayFast.packedGroup 6 0x23941f4804715e6037c04e8463115e4102685c6b9271134263208655048131d6086802895e70fa43498c75228e0e942318af3017a4c8c7174d05856e0ae40144cf9879a33e267dc2bd19f531d663a86609a0324143304cff818e0fea66ac4ed0d1d31d61f48c75008e1a4c482809d0aea301e60386d2996712c46054c758bd20fa434986c9201e190432a90d519650cae19586dd18e92d563708b54996709040138047196531e666a8c7899f70afc0144ad586ce0dac56a4c998512080a603d1550055000e028800287d3025c3498c99180e451c1d2857307d2113267cc11719b9301e0238097180e23943498c8f0cc222bc369457f8afe346a67ac2e305c20acc1a04ceba0fe41541078f3a99cf06b41c44cdd90ae0b8415b802899ab08641058f1a980f301c66a865f04b5335634982850e2a09240638487004e3b6c0158cb39c5e0f82653c6b9096a0afc34744e9894616142744c8b8ae612bc014810f09b932266458c891a153266364869319271b4c647c56f1935323662d924f17a52db604b88948657277c1958b6d17f10cae195941e9917337468b85131a99322628b851519a9320e1b189c8990350fc5118585142d31f69b393be98f728ac2bd8a2098f341cc7b78f2c98ef01241f0812105662ffa63ac997226e2772624c9dd13620c8c4b24325864a0cbc4a64c0998920dac6044c73a81e252a621c6b3188531c607b80f90d1d310e15f831098270ca44ef4c118aea11c2605c5690ab1301e5d091cc80c3074c0304ba589222e925fbc69d1a512ece5c5836b17392eb62e582390c7a1a4c32f88a1031a09725d2c3b70a2642f25d0c69317090dde1bb8db8970b1b2496b41bb939e272c28489d0811b0f6c0de808d0a0a0f6c2b78b850576304ca0a8ba1248216f433881bb036a2e0c0c0835d27ca0d64374823b1b424b8c330925d06292e8615d913896b32d645084437886e43ba5c2c08d0a0a0f6c2b792410b7a19e40da9139199606045c1c46f086f3a2421b90f696eb145c502497192e214444b54b5993e2142450f4b53a0920b425a7c6dd13652cee4d8831f12c9241e1128906960f05842af4ae1804e0ff2483c4250c5d20fe05d80b90715202e1d183fc8c53170c31447f18dba1f7e37289de811b023434a87c787b6165e36692d6811b0f6c0de808c829b127c583408d811a1f7c15a82bb0b2e1f7c15d82b50cf20aac04685c30f8e1b9492087f1120e20fc250814d1676301c0f4880a907f2d3c6058c7503d220fa483cba517162e8425086a11bb11fc633c924118f51f7e04686bd23f60234372808d0fbe1b745ab47df811a1f1c3ef913907b61af42b786dd19262ebc57081e92482241c1da83bb08d231c40ad87f1191a47e23efc6e50d2e49043ef8ae18d7a1b746498c8118f11f7e1ed8c730dba323c8098c788f8f023435e921a8e0f09f41c545978dca2eb45a98c1103d2326415693dc829b170c383408d811a05345ba85968dab0ef475a45978cf2490415d82b518f6488c5d7859719262b840f48907077a4e022cbcb8519ea34ec6218ca7077a165a0a6c2bb056a0f6c0a688c3037a0cea0a6c3db037a1b543e3861d18f62ecc3ef814d19664ad43e487f90c222e0a3efc7c70daa31ec15a87df1766128430e82bb05563f9c762940f07764ddc5ac4bb399060aec155940f108a4ddc0f38aa88dab0f6c0de82b50daa4a045fb46d58f8e187463d82b505760aac2e18c770fbe128436a944118be0ef45d946d5978e2f6c5cd83bd0da931ee15a82c30d1a0f6c2b781611f32157c2ca939098ef0ad49b747c78cf249022cbd3d525564ad2046ccff14860f6c2cb808d19fe31ec0de83db18e61f1c6498c810dc231da63dccff142131ce2c9921898df006c1fd408d8b2e33fc0468b75837a0f6a046d1fb011a2b865aa86e117110236046921b24821b3481d8c93175e07a43f88907077633743708c6e920f4fa495a47f187b6149471d47c79a7e320467c459787b61fc43e381bd2436165c64991fb19024e022cbd1fb02c20d742cb8ccb15c2241c90d4ae187b615bc0b0937b27c9241e0b0835906ba0a0c9f2801918261a5c16e82f924da12741ed856f02c234240838225098a1f244068eaf084a4ca42ca8eca8b2f0f6c2b780c70b2e3b7c99447c787b606f43e38cfb02c2051c30e814d141e32cc95a87c3227a241c69586e11915241e251927b0a891f7e3ef8c7d1a391f7e5708ceb16ea34145f283bd093e07a448347c799f605840a387df15c218743e38c7b19021b846394c7b8dc231ea3e3c5850946322464087c699131b844e74c7d8dc23222570cc7d0dc22b8263ec6e118f91f7e67d81611a421f7c6808c8119cd1f7e67d814709461f7c6408a028fbf2da4670905b0fbe4332690cceb1a3a2dd468283bd093e130c3e487f925fa079458c4cfb87b615bc1ac93e51a924dec19a82dc8fe30f6c67f81bd0fe132360ac8d208fe347ec1ed86cd148e40ec89c921100f6324c67d8baf0dc22d5464681e90b0a4c340a385450fbf1f7c3f8929ca61b0d74112943aa27344e41ed52e986360b72908d0ef02b6121474451398ade0584993835906ba06ec2ca859723d9416e0f28b04a07b304c1ed81bb019610e42ca9328a027127c7f34eb5877632d23e3c5450fbe1f1c95a83bb13c1348e1dc88c099ff0f6c2b793cc99f712842518cfe96d7) (ReplayFast.packedGroup 6 0x45cc903543f804a0f8aa1dc7a50e1950de0ea8281040131de07d8c76a86b0104090543189060eac200542da5a617aaa0fc3a5177550662208e94a82b03cc0a054138512081aa03c1ad0285500e2ca85bca7d7042443a487f81aa21fc02d53e988ee125a988c56b2621452e08b914a87671a242ad855f07662eea9efc6cb28b54f762428446a7ab1a343408502a79b25d428a896ea7871b246b953bf86f60e729dcc4af09b54ece65486530c754e7e199914aa5bb0ccc7065141901a4b727c8c6cb1f2115168a08544a723507407d8028a71308f411883daa707036424b5381830a05aa94fc04d253d4df62ff8730a6f7066c2738ac283bb091412081dd0c754dbe07d92b28e3b00bc38e53678b9618f2977c56525dd4d7e17690a2a347496c95591a2a673035402d53338dfe01623f5c6370891192632487eaa6531a2c33e8314a64f0abc3785319a34217ca986c2b106c60bba97ec80925bb50f4112825aa5531a5434784cd05c14a1e112943ca50308e4999527ba44217aa908cebd04721dc2903c26b2671304604b8c10960f15a45834c218ae230828c5c637273d45d60689206916f158c45b50d78aca45d2848c0f3266d41ae88f802aa0b309ec96e41f380a207ca41cc27710713fc616083569c0711dc7014ecf880e00cc02c47498e921bfc02b800503ed0a860368ff085370a8414d80ca9c330124892811c9ab701040314d4f8212496a6a4c04907c133e615c82de995709f46a74ca584fe48d2647c26104be0a6c124408b8116435a238c07300f211c25fbc07500f2157a5dac13917433dbc2814b5782720c5242fccfb1a15213606d809c8a33217c28c884c912b128426342cf86ca266a148c1b107110436167810d0c1a45ac44a410d859e0a445fb85b3021a2e846478bb507ba33e20c3d05916ae41aa086c291059e2fdc12f85b323161a4c15a8a63046a4ecc170810d11420d04767818697ef0b3c5fb8573194a0f5c2394ca5994a0a441678cab174134c6886888099570a445fb82cf0ae60f3434982610da649ec73486cb089a22ba652d40317ef462c1958bf6994746fc0154bf78522462c167834317ee15d43498261054a019c9544bf785220b3c6478bf7176931fe05d937c98d7067c8ad4c51809204822bfd3eb0afe34c2603d077041e3cca5fcc71700552ed65d0825f00ee1a4c2f48bb5250e1b4a5fbcc8f27492ebe2e78bb49743097c13085eb053a173c2e5824897131ae4a164b839ab62fda5aad38304bd2bce4b385878dbe2572148c2910636161c848869323264b5a573c951064e267239acd492601161e8c5832b0523183439a8505191e462c16786930522326c96b86c90d962e0c2de42918522462c16786931936165c96b86c90d0e1b2c9d98c07221a00ac3af8e190b0e207a148cae90d2642442cb8c8f23162b9c93d829095d3462c3f848b98caa4a043304255844e095245bc59322fd1cd630686932122165c8c582cf174222dc0e590ef079631fc991903b11721cd245bcba10d264244647918b25ae1b2c6038ae88e6b22dc148ccab17122c9c5fc8c6b15e60a440f187351a412b9e8c5909117421a4c2cb88b98dba2d548fd8baf0dc2328c6288ae70b8e191c1138d21117218aa649c81f0b0e1d7a603c7171a26324a574c6930b2e301c9088660916f1b946528ae90d3a22da5d0cba121214ba61e684ad09c14b8e328863ca423386401586d2a123462c64d50438d6a4e22818c07500ee0d727cdc07924213e562d390311f1706c41ac4ec59d8a42447cd825120993b16762824d04a63e52762cf8b049e410a5abc6db20d12b6640f802b15b21e62574cbb115d22d5c0f18ec4a58f09e41224a9b95361122940c27904fe18f293dc6c9203d49b613c8240a447089c1a4521b8086443263bc1a7027d061e15d85750ae61b3c34985eb05c2449463b818705f20d6270ccd7f1c31323e647918b837a47e22c3d18b0b0e093c3ee4d8d8072363290cc6dd217947e68fc8a350dc6291a908c3a5005147e636e913d8dbe28ca85ed13d133139fea03898e976b0064013854e958703a409743e985460982167c2cf07d21a4c2b981170da61a1c17043e9859e0fa40c686930da642f434392e8859f0fa43498bb50ae61b4c36586c90d0642849c7802b11ca1e641cb83990312220473f876b059e2b1436e8ac2976b06345da51cd8dba45563718a34a27b0cb44b34bb5a27a0fa447286930da61e640de88e50a7a26f45da82cf03121daa89ec3e9031a42f289cc0df1a0144de1418248a19b322436e9368a17b239434986d30d0622042f5914721352b66364917d15b14276312822aa1370e5c0155097a64600aa1d8c3b1088d416e18a8311035a04fa809cf3b2136084c83f4a6f884a29ba7f3c28704053e66145865c9edf12241fd415782ae06840824af395e62e2244dc2b311353b7e1a3894e907720ec18743e987d21a4c64d92d70d0617aa0afc5690972057c76f8f2d9776157a76fc5691816156c224815f21fd324e654871687d30fa434986cd19250fa630683e89d971adc67d868e9d8b2ec49278c529d6b0e8c4884eaf874634126eccad315be0d8c5744ad595aa4b1c5644db9848e34248074c7998f23c3c7b790349abb5064a094d29a13a416412690969a43078c9274d1d862a346e07f868e9a2f2c1495a8b1895e735741138c6a87d3)))) (q (q (ReplayFast.packedGroup 6 0x123e205840708061a4c34a824b0df21bec3f3921710321144248848f08aa0f7c75d8ec10906437452e949d07ce14fc2728ec30322162a722c0cf250536a6348869706860cac6d44e2585463806348869706860cac7154ddf87422f42091c04502452f4622986730c4a2b1e3dd87ad08611c4e02481228ce7114c9f443e7854a2b1c667807304bd07e6348869705460d0c34b869105460cac5e881f901ae3a720fcc01d07ce2b1c0fc8bd11c5600c415282a30496009400b84750d2619cc34a8697023e39140e481731b5216b40408e9d0e1a1f0424d8403080e0f9474b43e7818e07e407980f51c1e38ac5e8801d00460a7491d8de90ce219e41898e930402392c10781cf0e2507e600e80230ce219e434886970cee0a9414e82a306860cac6a08ddf020a37a40fc80cb02ae06a41898e930402530c1768e4a83f319e433b8ddf020a2f4415186970d220cac1a186931c560f9c7508e9d01ae039c01280170d2a105c1f281f89bbf03ec0d0801d158e11d415186970d220cac1a18e0f17a23a7406b804d01ce1b44152829d038205cc0c782591cca372c657ce251d2507e634986910cbe187c6ef81f90df24afc76785ff1ca107e634886930c3e17b4368879d03f2120c24483f70bfe11a47298e5d1ca2114c2178407195e161465b41f9a38647041078e6303f2358482382e51d6e46e473c4ddf8bda38046f78ecf0bfe1be46ef91c3041e35826f1c6910d2e0cf45fa8ea09a831a4434b8343065637121f3cbd1054a0a7415183e697cf252c4ab810912510f9e28280e7004a005c00e86d117ce16f491a81a5090a0f9a5f4c0d71bc50f9e34986910d2a1a5c1a1832b03823a746e2817316da035c38e83e71d2d2f9e33c86770392055c0e24bcd979a32025e8c017054a0a8ca734bcd8d221a5434b8be7179a141c2878bd0979b2f9c348869717d22f325f3c6930d222f9c5e6850b1a82079c58e4be78d261a4434a85070a1e2f9aa73c05f1af52fa62858be8a9cb0d0c72554e3a4fa125a6bdc6910d2e0d0c1958d7aa963011ca5851ef84e247baa70c35d03520d5a167c2cf1339537e9c68998a9bb1a2c31a92e6a9b71b7c4b354d9820205a2643cc2718b60d8c6434ae595724d8457254d78dc2272aa6ac31f12a5152e071806688c311842a59462a9a7254437089669e0f12a49e74e39822e15cc71c44718ae20f5c2384ee787a64c2a45ec52b25f121f636e887c8a8710a445e854288bf01fc22f4ee580e601dc12e4dc180ee01d46e0490f9dca23d647a8ee3049a3b9a47ac24f04a23c32465c5a91147158c2af487d9196243c47a88a31e0e21f2a68c07900ee190287ec4d707c93c2e03b807521f93b967728f0b04a63c8aa67c4b10ac153368b5846e858b009c01282c4a44315c41eb922121414d4612c827d26a20d72a0ed41d046a32faa0ec02902ce50726cfc07700f2367aa65c23925aa532612f80df01354a269448818a98f06f4a62d3e113b9530e34a869729832604a46c9a3021224b2a30c32d12bd2e4e3718b92a7971b8c4ae538981d2066c0974c61872e31829b4c0d701aa3a1a0fcc1cf041e07e25f3cd0d03ce2c0a5bbc6dd16092cd655f8be703ca2cd258dd3cb16ee078c58d486588be21942f348058cd60b4237bc6f71009341e0f28b2e979b1a4c34a86971a0e2bfc0f38bcc99031a4434a869728c228444cb8a1f02122514640832b26d206f451953698d222912640c6910a0a320434a8a1109821a5c4cb8109128a52349b48693147225940f38613147e17042f187fd0eee493c4e394ad0cf21a4434b83ed296a0d0c47881b92712032aa46c6970d22265c3498a3912ca079c36886731c5606f4a4654618d2e4d2ca3086950dba284aa5fc6dd13e5518628a8b3d0212518436e81bd0fbd52f636885bca9771b844ee54b9847246b22efd18d0bbd52de204840b1d7d52d62098e96a967035c76754b18d261a5462554af948a28caa56c6710cee06940d0850291c3166447054ab932e07a451c4c81820e1b4434a869719013efe1ef8d80990338e47df4c7b990231ec51a517381b245caa54c6b70631529e28185211219529615782270699528e2e8863ca27f1aac89f4e2f8d2a38baa50c1e7063e527e1568844a93b13bc52e549b86c20d226bcc0191af1526602280a0a92f0adc16e549581c2070aa49c57107ae136a42fc85f005132962468ca49f1706ac7c5549189620ec2177c1f105620bbaa47ccf5068552363698d730d2e0d0aa45c25b15b10a4ea2d821905254ee634a86cb1f912d1e2b1856f02d52ca62b993b8909b00fc4264aa1968e2ca40f38aa0a913425c1d2802aa90f12a485784db00924472a42c86f0ad6147ca41c04909b54b8e1b582b10691481e2e892e2800f001c06b805b0e061f0438086f308f6481c373849aa90303d407c855aa8ff15cc270530b89524c2aa3ec6511d0151ee1438200a8f3033c02d5477850a0922986c6ab03e24c32a3ac57109c551ce00d8062a8b700c4a2d547180620162a37c20704060bf48a74e418ad63902a36c02d010151ae36e8a3aa8d303b4097546781da0542a32d2750481518e2428900a8c31b744a3545f8a7e05aa95dc3a907c50a4e95d8292a8bb0f8c012811aa8b7086402b5459a66a1d52a2bc02d00b151563b586d2a8a301fc4be544182d250fe00b943e86970ac41a5517384d6) (q (ReplayFast.packedGroup 6 0x6840cf81a31dbe3d2a7fac65f1ec93fa606b836c9e071cc47ad4edf9eb23d348f3827305da3fa2752c2ed25e12d0e93a8248872303541b6cf271dc10a4e06a839104d20a4c1b6824b049a3d4c1a28b429073068441c4e2588f23d7a41ccf4b03463d640d28f63033e3d340628e25040608047fa85ed05ca3d945fd872b0fda20e2712c1a31eb2067c7a68e2503ae075476f8f529c4b3c9c0c880c51dc217fc1018b01040e3d3c7818f5305ca38947b2806f04e23d2c7af8ea501ae067c8f391d69ff306947b14ff5818a163276fc35f1dbd3c0e7a782191e053fa603691d69f0b50dc0378f529ef3035c94f4f73891610027b6c0e51ea93da63e0872c9e57039403e4f2988ee0e842184f2788364cea781c65f1ea9204e14592e509160084065464f9eca11ec06c85ed04c6032427283ef10263d2c02781991e4e3d4414086051ea6499c3f6864b0c9e189436d8f5d1ec647a42778f029e4f066402782ed1e4647f49129239001a07f2791c00900163de2409c3f510253c0e2c991091ec21844866474583fa466c47b465b9e96066c7b181931e9a17b427281d31e063d6413e8f5505163d9432d879f1eba18943a28f4e9e07098c0cc82ed25e607f277ec0631dc1196e112865b29453b567a583071eb1346e07e8d1a84db0744136820f03ed3b0e8cb81329d6f1f0496185a89d4b365c6ca847708f23d747b183e72861315e09e8f4a938b0994126829318ae2712301c2871b2e365401181010c061a3c68586b50411180e01182870c06080a749d1c121960b9418381331e9539e627e8f629ccb11ec7af4e63836218dc465c8cb0b553946037826f23f9389610d820f1eae0bec7a84e1ba8b63d3a707c1a325b1378e06b805a9b97010c8724dc5849a082c14a4ca18742399c7ad4c8380de41c241bd1b91e991d16105824d0e891e7e2ab911e839b099c028883724be48540e681d30fda092c7a9864b236e1e7c310834f27c911ae000800b08d531368ea8f4a981f08647a74c018e4603ec7a681951eb20e5c41f920a902709dc23d83f907f6139427e84f50bda3d8c7b086db033a193c92487e9102524ae20992e481e3068c07848ff8952529a452c60928251ca661f8ca106c6319a387c70f181e0dac626470f86ce0d9460044fb89e613ac34743e789ee13ec8a742cf8292320c4ef40f187ce1c3c0784149859e26ca078c729051218241f3943109161974319814901e2229410348f58b8217ca452c3ab017e341434b813b1136434c27584f729220ccc81d8c8503891c3e304943122d60a246da8521095243742cf8c15040d05260a480bf07ce0eac30494310512081c09d8727003232bc35c81d709161974319916b017203c4452870f11fe1a3c27588f491ff105c739470f914a0f9c304916b082e052405f83e707561824a188289040e04ec3938019195e02e4078870f182a19dc47ac24b24ba23fc762470f84961824144820702760b942728191017203c40d584f728de3ac471d8e1b1bf209bc126834711ee3a2c3879058914b052405f83e707561824a188289040e04ec3938019195e1ae40eb802309161974319862122d6187407888a50d1e13ac87280b9068604841cd81b304b60264491892b1dee3ed410c8fcc914b105ca5645a38dba0a863718b7c829314140d283e709161824a188289040e3054a488c8522d6114405f83ab02761c9c00c8caf05ca073432e862109ca187420181910172197c20d819f068606cc12d80991b8a052447a82a08293168c0a488a51b9604cc6f18251049a3db26f1cf69049e3fe26e5c26f0e4a442c90486ff045a51c4a2b83471ee505262d181490266442c37f947128ae3e120a4c04d1b9640147fa90072012400c134806d08f20522150cf291e4e3bf47918f031e56036413484790541372e06a80d7201537169e6897c9b5f537c5094d7b8a021a3a657ccfb21a5305609d8bf58d72140a495cec512463f1c77b8fb51f9a3d840678c14924725bc495810912d1150e25185428c4f483c7f0449189223fa422b8f5e892311642298f5c891f035c491867287cf0a24304848b0e4e0764320865c83f30a8c2478d7b054607e41f392e11bc50f9e15186970d2207e45fa833d0c4e37a46578dc51902139c75181a507cd07e6348869705460d0c24881f925c23a820fcccaf092237140fc8c8109ca4cdc33886791bd20c4c27381a31d460f9e24483e6995f07e46574d4189161c9c3048027080132be34a869728691f9e1518342891f1a4434b82a30686123c12c80731c4a07e434886950d2e0a9414e82a3270e35041958e65195e37a43f381c503922f340b9818103463a847078e930a6e0d1c27291da8fcf36bc3688e9d01ae1f9c91a85bc9b5f16b401884751d3a035c5f487e71d4132be7328073009a01f40d08475038205cc0c08e9d1c1e372c06b80eb195d1f9e02685ad0b723a8c23c8daf0df21ee489787e69b5f3a8c0cd806f0f5609bc1388e931d4a122c91d4da9880601623f3c6930d2a51c4767840307be3a5a248c6910d2e0a8c195448f854636a424782a50546092c40d81730d221a5434b83430656047c6a0817526f2383a247ce250d261a44201865f0c3e17b42478daf1daa12442ff8e568923033c1078d6123861be495f448f8806389415180d71b52123c34886930c3e00c495f8057043617fc348869729c9) (ReplayFast.packedGroup 6 0xdb40ec80fb1e9a01b405480610192009427e840107f217b420192c483b3018406480fb1e9a03fc07e8025032e3d8c6cb8d9503b1018607d8f4d01fe03f40128d971b2a0d7c03081971ec6076627e91050801018600e883906be032c900830b1eca3cac7aa847b086a03340308f590c063d4407d8f4d00da07342138f5d06be03ec7a6806d01fa02a401285ed28620fec891873108363d8c7ad8f5f03b23b82213c30b1eca11fc00e883906be032c06680611eb2180c7a8805101f63d3403680fd0152039c213813922460e347b18345032e46c447d442786163d9423f8425086a007441c835f019603340308f590c063d4407d8f4d01fe02a40738025080217b437788cb1ec50c2e41c80611eb203ec07f80fd004a365c6ca882106161a3ca6e81390c150c2e1af8d951b2e20e407d80fd01fe01847ac88210c663d7421a801d019603347a680a901ce0c2c213838d07160d141c791351eaa0a643b391bd11f63d8c27f8e628c0336546cb80fd01fe1802319c6330c6e109c347482186be01847ac80ff01fa365c6ca86011f311bbe028806d032e129c1c982e52352381a305c5d11ee510d600e883906be032c0308f590c063d4407f80fd004a365c6ca910708363b8410a82131eae3d5417b8395107d109e18592e686bf0d7c3018f510c0a10d47a981d308ea02f40308f5900a203ec7a6806d0152039c244848309163d8c7ae8f65032e150431287190dde109c1a2882119423b8410a82131eae375c7aa435f8c063d4430284351ea603ec7a680ff0912120c2458f630ac23d747b281970a8218941af8b14886b03ec7a6860b032e10d2305c48301f63d3403680a908ea180c7a88051072646a424580e700463d741af8249068a23ec21a435f9eba11d403680a900a21c642138621201e0d7c2a0843589123d8a1afc475004a005c21a8433074211447ad841307c501861af848b06be03fc07e8d971b2a1804012835f18ce0d7c30280fb1e9a180c7a8802501fa03fc685882723520d8407380231b2e36547b180611eba23ec1a38f530c1618d434785011ee501867a68061264211242b3855a80c30144310863700c23d4a685cd971b2a319c7b1847d1eba33467b98cd11af5319e27e8f72904f0d7c30280fb1e9a06543018f5100a201b407f80fd0152365c6ca83931c4a3d8c7af84771eba13f4300943086bf18147b280fb1e9a06543018f5100a201b4054835f0eb20e4c3f4882709ca03ec7a6819509fa13d47b18f610db649247af482781f63d3403680a9032a180c7a880510eb21c642138025104e3d8ca1883fd1eba104c7af8541085e3d6a413c0251c111d6607e80fb090211fc7b18f5d224650c21afc83906be1ad435b814286bf17b47b280fb1e9a06541b086031ea2014403680ff01fa02a407380250046365c6ca868f0ba217243058f5306be074c1a38759104e08b43128f5d1cca0e4c64191a902aa14fc7a790f703ca3d8c36d8c668eb301b405480e70eb248248d4929102aa11fc29f911f1eb9182e1ac82488c0b3fa47af4603a01203f407f8d971b2a0c3434780230c0a080a059c6050c161a3a054cefd1cc2365c6ca86031eba02cc7b2827701523d62059c025004647d43048633057e45c2054c2631cc2008c1008f5f0c063d742418efd04e23d4c31c8e61016602bc05480e7004a365c6ca82e5057e0c1c1848d0b0d1e3d2c1fc84b923c2100c86e872d08a23e3a301cefd1cc2098c0118425225e0afc8cd8f59060e180c74082028c0700943048f73096a180c082519b857e3bf473080251b2e365413b826f1eca3d4c304863522e3342c7b9512f9cc2098c804c02304013bf67308263004608047308efd1eca09c47a9936d04ee3d641a98f4d004a007400b9411068a039c41c82e5060e3d2c08284b925ea447c7b18f5d11f61ccc8ee8bfa9dfb398413180230b19398e73184b90b5539867a882731eb2099c7aa801d24763d4413a848b1ec9381e70388fa99a3121c3199250999b104c7ad8ac78066249e2d7847917d10fb641c813e83b3013423c8fe9158d07564938d971b2a0f9c7b181d703b213ec7b085af1eca07547a9827100de11ec7f4802700320fb41fd937d0806106c7ad8ee1009a1bd48f484b1229e14047a5819b158f45c476746f588f63d7424890090c4a0e8456343ed9eca3d4c138806f1fd202f424183ed1eba190c3128efd0b1316bc23d804d081633447308cdb199a126c2c486f4924f009c20094311ee60ff423a84891eba3d947b189271ea207547a98625082e106c2098f611dc23d6c90785af07422b1c412492789123d8c23a8403082e106c2098f611dc23d6c90785af0066249c872c20f1e9d434e0cc804f1fd2427486986f9245e470409991e109ca00248388d411ec9434e7f48d971b2a3b3c7ad8bff00b2100c2058f6125a617fc27d83fca13b00c47a7507188f609dc8fe4e4980a2074c0378fe9042a0b9c72486eb1e9a48e49258e511ec606647a580fb253635d66ba8f60980301447a9806f1eb21be491791c30f56492c7b18c011eae085417386ea98033d640cc8f4b032a3d3407d883918020e6c179813f03920d5c2c9915aa0b3084c99c500b87363d5a804cfe91eba124423b8494a00f0e541c5500584e24272801c92b1ff33b3c7ad48399ebe20e423c8ff89dbf13d47a548399ebe3fa441c8f510322))) (q (ReplayFast.packedGroup 6 0x1be48e1826d1ac23d4c7b2848b199d0dbe7938ee11fd24afa1a3cf5f06de197c7b283471ea217b41f3916b1eba11fc7938ee11072365c6ca8fe9084e333c2448f631e9e1b4c1078031086a3d842dd8908886b102c2d78de11bc5109e7f4836f0cbe3d941a38f510bda0f9c8b58f5d08fe01c413a8f271dc23d4c0e9862507da3d6c1d1873107fa3dbc6898f63049618fc80285890eb63d844798ede87db11fc2038dde87cf100c1a38f5106de197c7b2827508263d7c7ad83ed1072333c7a98f271dc200cc7af8fe9068e3d4423d83e700f2032c13e8c0100b10f9e7af88391c6a1bd21b7c3471ea217b441c865f053e0a8c7b28f5f04ea0dbc1f68ccf07320f9a1f6c48906da3d8a1b7cfe9107239941c78f271dc201341af916b09123d747b1807107323d6436d819d07261c64951879b06de19348f783450c424b1c7a943e79ea63d647938ee11ebe3fa423d8c011c92402a1b6c4131eb6105c7b08f27158e3b821afc0cb00420fea1a3c5ed04f607647af430ba29e080a17ece791e950a56126829485e3006c886427f80c20fb213cc19b033a3b520ecc1d9091607560ea927083b3039441c88b2826720e4244813304f6039445941338912365c6ca8f5504f2100427284fd07ce3d2c0ec86f92382081410182e5050e04cc0cc8f5884f309e47b0840b1fd2009c1cf83a307563d6c7ae8477160232647a98bd11ec909e620b91c683fb0b9417d82f505fa0bc47a590d31eb104c610c8f6c825b084c1c8922f00b904a61c8849a800f3d6c019840b0426123c7ae87030f821c0437986f92382102c1098267072220e4241916b28621cc42728f5b199a3d8c27e8f4b02063d6414c838f000e04a46188132825302c40c982791e99001e01986f923861bec205821304ce0e44026828305163d4c7b2806f0dd611ec3d5800702524a52081cf4b03323132055c5cb0bd502a61d1892a80c3112c770812d0bda02ac17280611e9602a4012801d1b2e36540fe8f5105da0bac7ac8f570262029c0cd81931ec63d3424483970202040c8dc923b1ea63d540e9821303ee470c37c836d00b904c60308f4b015607f47a882eb1eae0bb47ac844b1dc204c409685ed05ca02a441c827f0616401c7aa430b80c23d2c2258ee1026204b42f680a901ce00941c882130616122c3a4910b025e13941fc840308d64b12185c0a9072204c409685ed08963b841098c831ea601847a580ab05da3d641728f65039a0c2c036838f106d0c2e1c881cd0532002c822876884ff09f41418f551ea60e441098c8283fb17fc09641fb9ebe11e47b14131825a3d7c23d85f91ec904b67af8025025a0fec20180611e963fa40fd8f6303fa3b8409880b103263d342098f5b1d9e1c0c3e0849708a223a4248427980663fa424784971eba11444744131804a04b4200806103fa3b847f484e51e96039c0978131221611ec37f90031ec907f6012812d086907ee7f48025025a0fec0308f4b033611e4098841b1dc104c6012812d07f6100c20084e500c23d2c05480e7025e47948858001266504b60308f4b0152039c23a848909063d8c7ae8f5f033601c47f491e51ebe3fa40308f4b009e11d42448f63033602a42418f5d00e21eac37c802509ca139c1fe8f61082210647ad8ecf1dc102ae05584891ec601847a5847503363d7c7f480e70152120c7ae807123ad02ae7af802501560fec2f683f901523fa40fd8f6309de3d847938ee104f204c42058f550e56442c09691850dfe3d4402c800503f909e601280ab07f207ec7b184ef1ec202a4098872b2216461420586ff03b209e47a841fb9fd2009405583fb0bda0fe425a84e500c23d2c05480e71b2e36540cd8479244a01b47918f4d1ea2040405940ab83f6442c37f8f271dc202ac7a8812d1eaa3d7c0ecc3911d9e4df47ad412d804604b413d81d881573c9c77081fb22161bfc3959185080602a413c827f1eaa02ac096427f88263fe47af42798426416400281f483f7100c0308f4b04f23d6418580a70162066c0968f631eaa3c9c770827f1ea2084c09881fb1ebd04c60308f4b01ce139409841fb8152009441c84010bda07ec75b874c84ff0a1c13f430b80c23d2c07391e084f301847a580e703324782096c0611e96013c05480e7004a0c2c13d827d04f23d447ac8f53033201bc096860523f90c2e00e8839262509fe00e8839019601847a580231b2e36540cd81931ec63d342aa81010166080a0ecce650b1a3d92096d1dd247204d46b488e681ff12242418f630a823d72030c0a901ce00946cb8d9501f603f407f8f4d00da01840ec812d1eca09fc145828505123d547ac8f531ea20e441a380510616319c7b18cd11eba23ec23e91b0861704b43008f64825b03fc07e8d971b2a4414030812d1eaa09ec7a8805103b203ec7a6806d01520c2c3ac860525210c2e07d8f4d00c204b47aa827d1eb209e47a9834704f63d440e981d9019202a40738025241246f411681550c42189429f93211eb904b603080c901fe03f401280231b2e36540968f510166100409c8204825b018405d80170616084c0968ee086170e440ec8061019203ec7a6806d004a0c2c7b1848106be3b8421385ed086b106c1fd442787223c047a7435f83b203ec7a6806d0152018406480ff01fa00946cb8d9506be0db6201910686bf4b1494f85ed00663c0a185ce650722) (q (ReplayFast.packedGroup 6 0x80a0fac2a3073907ce34886b3229229f4189839d25a6335463b41d980d60994127921483ab403c95d863a83a70abc0f494a5044e4c540ba82d6839b12a4a49419982123dc42644149879a0f7426c8cdc82670f3ca3a41318e3e042a096c573284504ae0a38e76825308e4320410388821902058c11905c102b63668e2e80c31a2c33e831080bb11e40ce87aa801b0a2c91b400b88c64fda004c0f52701001e0a482cf06ce0dac4da40058082382a001c43b1d01000600380e51eaa00041348f5904ca3d4c1358f6504ce3d440578007019a02f47938ee11b2e365430490cb06020c2466984e51c363a4c37c400180163d2c00380cd1e4e3b8400080b1000a0024900847908f6000c7b18f651ea217ec0818f5718c23d62004c0091eaa3c9c6078ee0801300047328ff4800b0004058800b1e96001c06680bd1e4e3b841728f5f08f611dc7b28f5d075617e449584011eb613947618ece80073c9c770847908f63d8c7b286090265000600080071e4e3b840988f4e8003000c00480011ea2001418080072402002c7a5819b1ec6064c7a68f271dc2365c6ca81330aaa02ca002c0070006001437c875300163d2c0c98f4d001200347aa80cd01763c9c7708061107202b47a9805d1e9d02b692181b9237101760e889c4800700240018007019a3c9c770804d213a46ea001c0611072365c6ca806f00e201b47a98f5d1e9a0d4c8ad85510da50006004800b1e9604a47a781cf00021be48e181f505d63d5c1cb8f271dc220e47a781cf000e033405d80090252000437c91c303ea0b943a9800d1eaa27147a981f700163d2c05691b903e6064c7a640018252001c0668f271dc2015c002800100050016003800b1e9648040cd8f63019a3c9c7708ecf00ba3d6c20593171ec1000e0068f550252002c7a58007019a02f47938ee1009a1eac8fe91bb00061be491c800509ca01740fb84030bda0ffa056c00b1e96001c0668f271dc201bc03680ad1ea63d3495891988253001c7938ee104263db207fc3a31b090026004800d1ea900267938ee1181e3c9c770909d00163d2c7ac81991e4e3b840268007019a46ec7a7800900163d2c7ac8f271dc2086407f8f5105da221207fcf8500133d6407f8f5102523d7c0038f4f00120b940058f4b033203347938ee102563d548f0919728b504ae7938ee103fa3d5c10d88408253002c7a58199000e03347938ee1009a1eac37c8f5f001a04a47aa8f5b181e0dba094c007017a4df207fc2e5000e03347938ee11c263d3a006c0e5000d002e00380e504fe13d47b08f271dc2002c2058f5e801709fc27e8f6309ea3d847938ee11eaa002c7a88007019a04b43de8f5f08f216bc24d400b9e4e3b847aa883900c204f417d8f57060e3d6413f82e5000e033427e8f6304f2386c37c879105263d3a003c0611072002c00384891ec6066c7a5813f0016001c2448f63033603fc7a540079e4e3b840ec81d51ea2084c00581291e9606647ac883923da3d4c003800d0df2470c375812b12b104a6003827e801b001c7af8f271dc207640ea8f5104260e441b7805d1eb6100c1d183f8800f3d7c7938ee103b207547a88213072220e40068f5923da3d4c00385ed208e470c37c812909ea35d2094c1d51ea220e40068f5923da3d4c003800b1e96064c7a680750cb6032a003c00b1ebe3c9c77081d903aa3d44109839101fe3d2c0cd8f6309de3d84205805d0e62001a07fcf5f03f607547a881d91e4e3b8427a84fd1ec23d8c20585af025a1ef4094400d801606640ce82fc80173d7c0fd81d903aa3d441338f271dc2084c1c880611072074c7a9800d1eb600cc203836f253e1be4038800b23863d740fa848305ca47b41f3400d83a63d4c03b8f5f03f607640ea8f5104ce3c9c77082130722013441c83a3001a47f40388f5d090647b40658f59050a03fc2f6864f08d6100c52e40ff80e23d742418730801b074c7a980771ebe076441c83ed001a0fec8f680cb07f23d64142864e801b0fb491c81fb1e4e3b840ec81d51ea2084c1c8848b09063d947ae8071001a0ff42f6836d039a3d62006cf271dc201340ec839103f607547a8826709063d740389291237a084c2448f63249a1d9414c838f0192074c7a9883909ca109c7ac838b1db60b941a2835303ea3d3400680ff02a9109e0ec81d51ea2099c1c88f271dc201340fd84831eba01c438c87ef042612247b1924d0eca122c7b28299071e1b6c2c785ad1211074e7af81fb03b207547a882671e4e3b841098391009a20e403781d31906499c8fe85ed0eb61fb4917836f1eb60e8c1f6916b121a0fec7ae8f65019218948b9822d0c9a0e3c1b28d6b1eb10fb67938ee103b207547a8840302590dbe01984071bc50db60fd81d903aa3d441338f271dc2084c1c880611072129c172836e83f73d7c7128f6303b207547a8826707223c9c770821303f6040c7ac847b08ee3d947ae80791b410a062fc922883f7018441c813f09fa07ea0eac36d1ebe07541408f5305123d9406481d907223c9c770937d0bfe3d6c8b583ed1eb90db67af8f271dc217fc1b681331ec50a56159833505bd07560ea8f5e84db099414a41d58bfe07542ff8839091622ca0eccf551ebe09b47a8827b0bfe07621f3cf5906df0bb462b426d9e4e3b84872826d1e9d0d1e0198407091d09b67af8f55068e3c9c770883906de) (ReplayFast.packedGroup 6 0xf2442040f98b12062408d811f01f21e02805c3532349140628086b70801383e1cc8e0e98eb044c63a429d812e097c7b8829d054a15d40c78bdd16da10ec242843920162d54878815aa017008c11a8c6aa01303cc09f4d1b9a3604fa803c56d251d40161578f7e9ee73dcc1705003822e3b1c346947e9ff3045c763868d09b93fa68348f49041e423a6b8c20b1ae13eee7f482e09ddf3eec777820f1f553fd629891489fd31a3497c4fa5822e51fa7cac5631d593e3e2b290f29f0b470c37c90589ee71a342704a8f951e0b4a7b8c09704c13db608b947f0d1a0b7a786c2111e193d9635786c69ec715ac2de4f6184323c820e9c7f30ffa487c3b1877703a53d7e347835528c93d7631d8641050a51927adc2831685103e2e0840e9eb315cc2714f578d261b34a02938a9033115440c4f558dba4d1a59acb1b16692f7603a935297af50845eb8bdc9ea71d8c12a4f5180fe00027a7c909021236122a9cf4f09310ec62a9848507611a6e34f869a9e9f49f40424b898a56217e2b584e289732e2442f44b78d961a3c25c84b700512c26285851516113d3623d849a8e271c4c2f547a7a72619ba207c7f90f4e200c2f1840f041e17ca7a5c4671d1d3ca609484871d793c9e26b811e846f176411b863c8fd7121c3f54f2380ee4c725f8c06d17e13c1e273830c86a306a41a894d89a8717040f385e297af2fac2c28bd69a3f347c6a1457d8afa15ec6644f0382b63332780cf6f21d93bf65a68ac51dc307940f38b389dbf2f6c2858bd29dab2ab43718ab29d9f1b745104ecd89ea4cda761cd5d13e1088e934822294f70ef453a8a7a9d6f11bc96884689cc7079c53c8e629d274fbc9984e798b96187a439c5c110e53996a49868921411f4e28684a30af61f4a731c3291f49144e4c2898f0a2626226b4c61d0c2e398a1b1c363252635a20b7c16f234a009467f4e638d6212a429193fd290e1d641e48ba0839b148c0e64e6183564692724c33b169138d61d18f6e9c4b33ec01485d91139386e2cd8c14995732ac1c44e138d161a242a2c13902090d2e2a2834a9c170a743304caf818233ec6574a73973e29cc0848c5a9c0f44943894caf8d72472c6574d93819e364a701ca07021226326f1c4a92305377e7b891429baf28444a28109132d35d66ba886e86c70d8c1a54dd38d1620126d8c6df13a936ae3708a34905f12c44174d97855e21120ccc3bb033135ee6bd89d6905f20bc2ac427384e609bc8374b27964e1b7c58e482f896245fc737882e9b2b132495588209b0b4aac16b4d7b92be0ca44c8472989e239bc8bf470f8e1e1ca26bace5f116d2d0e34086790d0e1a345a1464d8c9a157a34dc6a10d3630b269fc57f1a7d17c635185f086130afc1844d6b8d2a3c1a6b4c32326193536366948a9a8b158ca014d1d88f64e0a0afc02302bd342e2298f28958f15ac5634b158cea2c525e1c5711785324e1308c9299ab1b249014cd3819e515a668c02d28f12d6635e8b58999b15947664589831216222c6c17f0b1932862549484834f069c8bd4c83890a3e5263ec2bf1a392e0e23a8e0282bf005c0af4b4d858e2d3256cc6cd15b1226e34b889a96b31a6c5c148cb91962d62633c5cd27fd318615e93ec98af45a45614c4d94ba11ba618c63b0c82122c98d4c0f81ba3a3a600c0dd25712f4608d811f0092435a186c19328d10c160128027060a04f40a080c507ea0822182c305061a38a25bac24f28d92d4e02383a508c60f8a599c55721ed1e5e33f93048db7067436d8796962b19f4345868309fd1ea608a810f0ba50a1e1438206881b1ea4206472b8e564e8453d4af78d5a1704578c1f10be50bbe35582ee95db105c9724aeb8ae64c2a0efc1ff03bd2b1e29684dc957b29742344a7d8b0a294a4f2c5c1227d271630b83de92570ef489392a50f91242608484c891f7178444388208be3171c32385f091cf186408648cb919614445ba48cb93c6142c4f2488598fa4c7c50448418ae2136a41fc04921f920e62e493ce906f0b147144827840e0a1c1ab4821855e0b5a402c313062a0a1c185479b86721e4616e86810d8d1e2e2e08a7a8eb7079c5b74759895242bca2584da8e9f0ac4967403980720efca1d80828e9b07a43fa876f100a17823a4c1030d125062395c507224d1c7e3a186408e3b0c8c4c146a9a7de176c8988019023519be2e086a90cdd1bde1578b528c9b05a40b781ab0ab11896312864d15ed1bd602493ad07c91bbe4cf832313951bae71483f88cb70064011811c8c9f02ec6e9464d95da18941db8af08c6701246d5462595d62bb2305c941141a04244c9460981ba027a302c0eb0e39180e1de8d448c0303e49d345fb85de1bdc89f43498c561e2c1a445e58e2a3e641ab458f81ea05aa2c6c0f52709162606e8555808a026a27fce2907f9129e308853a892f079c9da448f8dc633ba23ec225235a318a0a4c14922420b82235c6971a0a425c347444b8c82097c2438902884f15fc6a643ed804e0904123828525b50a4e0f3829305b10f9e2ec8102872308e412f438b8ae235ca1b6cbdf157a2ccc9508be086134d948d6837501f62c0418c43018caa36c217ed1950e9d0b3e68282e085330f6495e4293910e178a13fc07905124dd213cc079090a48b20fec1fd146628442838a1e83fb07f42f28a0883fb14549b141fb8cfe1a3418941f7818a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9e17582e7202940068009086a84b035410986fca84711cc38b5421804a006c08e46eb8bfa1baa861c4072185507605d80c50385506e7069252a1ff17f471490ff0dd540ce10e821b042a40caa0ccc930da5504e02482e28c470ccc7858622a80f477c90d8f72a80728cc2868a1ea7ff0ccc66e90f10c454fb68ef82e2a7d3477c90d926b85c21a3426f48eba4d60b7447582e2a6ab479c16f4a75877629d444152f58b86514a90ec0c9243916c61dd85b11fb53dd63658f74a5573b4c67d889c88e311c41eb92aaa3b34f249904f2d8ad6460c988844f25e918a63fa880910f650a43144437886e32122afc4ab1e5a0e942af45d3a3b2174c765443588f210d2299c53320fd4d0633484c6859f0b84167868b26810b3e2d982e1059e1a2c9aa53cfa2821dca89fc5c70c8e44fa7bac6931ee94f363658f748a17343c2858d26a5d34ba47b983dd19b94ed64728e6904c10b06160823506ba53842c74f2d89563cb497744bd897a21ea9d4c9f70a2227829d3c9390a2224ca53bc1e714ed4e6e9d4810ca7270b4433386bea72317246b5538ba1ee056a498c931139d4e16102801922194e0e08a810f1da54e0698494130cc12eae0f88baa90ff084c43f537d8d96158c9475379842642620a1d1d70c26050a9b0d36115ca0794595474f89421d3a1f5c3eb1a0947f628f91fc82af1a5c96b4143911e12b47049310828305040a180fd02ad4a8e8508471254648829bac3ad09b54a462e49290a6e71b2c8224f4d81b23d325bac0cf16e935567aa8d54a6e31b24803500b8352402a7fcc5731ff1057e012815e9eb70d3c7ad4bc3895a2f0a8ffd37123fd054e130815304bd4dc600b93350d9e1b34365803f008231aa225c44b0c7907ce19b81f28bf71aac2fd51bb809a46ea9b1c6cd2715076606881d8892f0cb424b53538516537221ac0d708694d4603993509b8b09946e2525fa8364e42608d41b2839241e82c89071821494ea0a8cf90281493608b9252889302540248472824b493422480c7024a497a9a7c3bb077227d2928c0c724a14c6e28b8a129d9f1b748fa4ec78a223b3a71cce3920064c6c763528b8d964a2c2588c289d5f1a5c7578c28a24f1a5c78592ea9eaf14ac0de91269a8b14ac86b91791a8a3d5c1e38448a66714848644d1f910238ba43fc26710fd346668c8d1e82c705940b1855d0d1a3e2a0b1c1650abd04de16184b5026e058c082531f8d0a1b4a98ec4110a054aae34492ab1da5145668885151a8d4c6e1ea83c71a094c4e9b9894aa61b30f428a8c2682270b7417181131a091b6e19389b28903120436d465b856e196a985c109188d3d5e92691089bc7041c0be46b58b921ad4254851f1942378c1e68f56a60b0f3415b91e6a3ab166c8ea517b8d2a45ea8fec3f523f94be6024811ca5e7047c00052f18dc23322326c5630c994b9e36e86e318794b6e3718b1ea5a71b7c60d52d18ad614ea967c0df0aa909ee580827aa58b31c408e52c3811e11ba95fc777269d4aee25a8bb48a1f0f3428752b98dba259a951c5cd0b9e479a584c67d0d161a0c3448693100a03cc09f80c5035a4a8a13dc20304f6096a1c0cb090701143e2e483dd0a1d4ac635e832a9c3712a428f8e1a95ff2bfc01552ab821e51fa952d30b0a4215949528502994f1a4c36485cb194d4a960d889aea547173c1018060976b1ae45da52959776056a949c3dd1da54a462e68f00a50745ac23641c7817a031c0e3527d8dca4dc2938c6cd200d49a651685151415322e1e38c8a97a32f4488452678ac61b4a0fdc1fb0615347e68f8d2ea4bf4bbc242924c83bb077431f52519f1e5104977524d8956159432680f50abd492e3448558996732cc73794cea4932d345625239a8c2264291bc6950d1e1b3c26e522d8d2a1b2c255868e95ff22bc6494afd80821382287c695095e3b2a1c0cafd0a1e2bfa1bfc37f0702032a6fbc311062a0dfc6fb52258a2225628f3c11923cd483e2d481ab0abd43b615d90ed06b1482e8ef8880a3fb32848fe5209a9061372900cca10a3e47f61f18de2a3eb28842858a12a3df28842878a34a3d30aec1ba939b26c9452e199914a9c4b1b2471251e7822200a28f0cc770631476e079831498fb31f482d4d8586fa032a262c49f021236142624cbf86ee32fa3d9c4a10f66496a8eac56b23a9475e28f8de2a3ab147c2de5127822e449c97c51cb94ba3a02749ce93177546de93a8246a3634e6418c519b9c52441a8ccc3291309074e2e181d2a32f0a9c33041d383a617828cac6e313d146162b586951d5945fe1568f7e82f305e42a348078fe6201ca1e517b895230a28b9d48117a145c60d08142a2d3056414d4f9f855e4dda7ced1691f3e11542298f9c9f3f429422c8f9ea2d33e848568457214d31ae635818e9eb313847ac84a90a75456e67f919ca24f045c893514f858a1baa898cd1b063144be34686eaa24f1a34a1250fda1fa24ca32dc65b05c1448e06f809ea243200489f50fd82122612879c3bd13c143b663b8312a1cb027c06f8660a1a70bdca034e4f9c9e1572865d47d0c3d427633081f9219d423e2ba93c29ea73d4c94e5059812e097a7a9cf530ff9216e214885a9fff03f48c0471382121c4c0004cd7a832059c7ff844106a61c7c31f8da101124a623b8c2390ee204a236accbb0daa335a823c7430d1d41162b386d28f03) (ReplayFast.packedGroup 6 0x12a47d243f384a205249268339037a43341c7861f0bf20fcca054149873605222cdc59b0b3244d227dc5f509f5358637189649a9b1b243658ba49a0b191c4b34ba5872e41aa5a7c65d0cc1215e5a781f114821b7451f81f1169d189e8b5890d201d124624886271fbd080636485d11ad5052634b81490402215c2b69371200e4a8c7c888a10cb6447c0158ad1a26e353242bc20102922b4442b4b099dd6082c7764ad184a22b44170868715592b4628f8e190bd61a0c556c5bb203d215e42b8200955316ec94741498292080419c92a30a7a215e19982510c1a2aa442b85ea95531a2c2e6929122b60b82552c0c72339215e0548660859f00941f242018672215a0a4c62306720b3c100853d0292215e33083878bf2187a176c1a5246105260a492e884030b3c17082b7057243c419c833304a20bb4866941d22261c8c10093d51ec2069474d826104823b52176c33304a20b3c170868105721a34884872327aa06944d742cf8c460ce412882db072e0b3c29e92df09aa04641c388570d2e187c8bd928b1d5a41aa167c58906661d1ca0e839706720b3c866865b1c3208047b082ed04c202ac1218ec515522ab45538ba515490bb67b08625216e406484582ed159a1b8c56842cfa2260e5c16788570c46046476985eb29123412167c11910ae094416d86230672187c8bd86cf0eb109461678251119706e4033479ba79625922b4cff907bd133e2e48b08859f133c2b48617059e094426785690f36358419c811720260b7a267c2cf04a2232c2674d618ae615d41ef48cb86721b1c30b867b0d02511c16f811707bd133e12888cb1ff2133a465c2cf04a215cc2ba810d07bd0b3e16782510ad20ce47b6879b837a14d22b4c251037a14ea167c2cf04a2400c3cd84cf919626f494743f38c3e17b42ff8f611e42189482f8f452182427c6b0827501aa4462167c2510ae615bc29a879b04a215cc2b788850ad2502c63d85a1217e430c7a44251859e0fcc19c825127d24b44a034201a83a0802128c25107e60ce4a054387a5f64052128c2cf07e60ce4199869704a20e1c7618f1d0ad6133c1518ae3251e207ca1b8865a4661ec2267cec30ad63ab478e850510ca407c26748658d9621941d293f721ee3212432cad9072a00aa267c3b51c86213c763897d1472251450081e500fe3b8c2058864870f0944167838709ae134c7c082e0870f09441f982cf137a133c1c34b63981e0fa2267ce430032009c6bc93ff09b2407a1c3c2cf07e6188c844825110ae0e1c90483a300510e1e16782510ad60e8ca0d425187e60ce41678251004e133c2828ec30ad60e1a267c2cf07e6094400c802727fe0ce41998697099e14ec26a91471d5a2d8c9dc83e9251e11342aa916300552d8e34b82cf07e6094400c802727fe133c26a8ead067214ec8a38b630d9611347b9c8af15b12d8e12882cf07e6133c19c82b725f6187c2ea85fd2551133e12892fb04a2006416783f3004e4ffc15b83390d2e2d8c267838696c7187c2ea89bd220509461f9862306720b3c84482510a0a460c761425187e60ce41678623202a187c844885704a20fa45b1853b0ad6451c2c48f7296c71a5c5b1425187e60ce41678623202a187c84488570d2e094429d8b6389be26f408c82db21fd09461f98339059e188c80a86970ad63ab47b98119228e02848468e4111421e64456875f048e1f741288b6307722dfa8a3ca5d1c4542362b58ead0142390445087990ebe091c3ee825122bd40562f5868b0b9a4052844c68d095a40568f382e09f4331dc18743f387e60b3c34b82e31d5a135426c879b0156187c32891ca87e70b3c1f982dd0ad63e06343928e9e8f3c2c1744f1f943e28a42c28a4687e70b3c16e82e30d0e0fcc682c4d9251d0fce53192dd26be0b7415b8f1f0f361a2c16785eb05c604641748d0524a63b0c30f83f30bf217fc33091350346423278fc2cf05c60b74343853b09aa35ca774c6df13e53b0e7748ec29e3b48944b24d059a0a4d52774cd5d280529267a28ee908b23d1a35dcf79253e033c7d046558caa3c7c20490888cab102c2028f1c859f4cec52486970d924b7432d901522ce0ce429c88cb0cc2195432888a50c3e1aec7b085cb015650d416790f1048234248a38f80a2cf4b7416e8a63073a1a2c96050158cb62924151839b0cbe4054531879b24da459a960c1a311720e328b3d20726ce187a167c2cf20eb303c130501d8c7a18fc03c874294934cec32d901d14920ad453190f127ca23c407a8243023a03249604a49a03a196c96e8697048e41d43cd88cb14920e6c8b38f61119626f44a48ec501ba182404c90cf0036506e88983f8a2cf17fc1024a49a0ea1e6c465901d0cb6091c96e941b05c629248b38ec5073a51ec1088948a2cf1e6c96e839911d6423283ac539067240527c0cec522cd3d867b08f811e26084c8264f61a0ea3d8481c543580924b12a14d2b912c940a6814820f080e417aa12c04907c9407632d8ae307d203749af8339072e14e446589bd251e3acca3b90f1260203d480e535f95c607d47ad82dc870f0fe41c39112a11b0b9c5a7cb4f1361405629c85350b760b74809c6871ae5404613394249e4340447904ed59d8a3b52808d08b080e4232800c40720f90bae81a8f8d04a241ba108d01305d6084410a8f2e85d73c8410e907485cf4004173935f2021)) (q (ReplayFast.packedGroup 6 0x1af429c8a888ccb299c35e810d1a023a3c1f485e90d261af408688571eae50ac1da8aad0dba486c85e86650d3a1afc41687c51a2e31e464c8660955b299c35e8221021a3fe434988571eae4e3c70386b928560ed418d921b15b22afc15d8db9155a2a2255fc68f093a332c36e86650d3a1afc416876f0f8a345c2618b6917a6078c64646658c1634443328bf295133d5c76289231f9a3bdc7da821922c9299e30c860d0b9634e4055466d92ce266469089c88b4722849b2819f168d117e365901e864315cc2f5938324f5088680c82211eae4c4c19082211eae427a190c22106423d5c193894a84430884336845f0dba309a22fc66d04422ddc3f8845f07d239ec151860d04422ebc1028f570b45117e544866d0442299c3068baf040a1b747fc845e9513299c336860d04422ebc10287f101562d8c42786dd08bf2c146708a8916d2117c6884a679eae088433693bc8b471af42d149758dc62d92336c66d0a2e25d436e8619183919b655f822112ea18345d782050fe23d5c35e866d05460fa473d89090b46292a484c1090cc919b655f89750c1a19b430c86650212299c1db8a648ccb19949cb86be8cdb19b441686bf0cce1a749858a6c8cdb1dbc3e289090986292c3368a50957f3d5c4ba86dd173525d67ab897527ae08847ab89750c1a2ebc10287f10d7a2b340558b63109e1b7455f8ac4959b3d5c4ba894b1eae1fc44ba8221175e183410286bd159a0a8c1f48e7b0b452b3635e8ff90dba2afe5e38b3917e601fc0f8833f1f1925d6110861920261b7435086bf105a1dbc9f5894688bf07c40f1807f1f05088630c8f572116117c110475181c60982110c6bd1eae1fc411083e911ca2b8ca1b82a3217e168e19f8c7888bf1b8c73f4221a116088422f832d06422b3222fcf57157e0c9c5c94221a1161b8c4ba908b232a422c36e86e319de168c86090bf21161b7437186bd25ce078c93087730ea21ed4477860d08be08840f88d4688bf1024205845e8b47422c2d1860d217e422c86086e318721afc416876f24c24b9a61cc69d0d4230e2860d08b1eae4d6285fd08b27952afe3718abea11718648458f5721774c4c193909f865a2602846c07f0ebe1b4a845c56b1eae1af419f933b1102407a844c661089e364e0df8300824b4fbc0924c3d97d60c8461e455381a6154a225c239089510b69448d9284eb09d4216506ba996011c1c8505f82921fc2823cc090aaa02ec124501da3620d6280cc6bd11cd40565809176a0271b747d2500f9a2619827fcc09f120a43927efd13b1a013e9698d89f29f43145c95a4f819eae1fc495c946b02921b744d986dd0c263db6520897f150b17045424c07980e41427b3c6dd0db71b6c4b34f57990e1fc262bc19b18ad3d166888d0f1e8a2c127a4d0dd28f93d1e36490469e8b4a845b444b79da612da790c07316a93c7600f80210bb53bb674d90ee95cf28a42148a00864b0c945734ee3a83a090a559ca4d15f201fc5594ed59daa43c2403c8072539332e9f28ccb16812a2e7ab8148950b1aac0f8931925411dee3bd87f51f252a0e5458a8309462a12606c61302910536250814c963b525c1024b0d8b864bf48904acd8dc62b32545c4a1093e2a2a283c6e518190e061c08b1d161a141c5814c878c320522552cc87287e193236acaa50da91806014860101e6140a76ad4cb008a0e42763c04502393b0e89c80989c333e841ac463d860218f25fbcbf729a1111601484450e3d108621084da97ef1a245fb4d6ba86211a269fc48d0b79337e2b58cde9997031412194e0835b39d466581ad06b134e68b58d570c75082606482089a5b28e41dd8a1088d715c475641dda2d60774013846a9a13333463d4cf993c643cc4f54cdf889e070221fc385087d321e9fb941f24a24cc2614c0c9276d0fce2e085ef234217821f6c5d707da0fca235c5d708d53026a64825a954b2a946148d0c905f164c4174bfd990e30241b2836717f930a61db83bb19e12a961dc83bb19bd2436a6883012039215e36592668aff1a2c98285ea83bb0fec486916b019207722b4c6c91c8511ae684863a887f001c2d08c7b2175109e92b8d3887e710fc32043798dbe29021afc37926010ae62bf84271a7e15ec69642518dba47ba0c5d1df05c1052699d825103161a1c0a482df0d961b240c48856831709440a48697031506ce0d9835e84a305248c992dd05720524128839d037e06dc2b44251857209441518f47036e44d42cc814907e6230c16e93d50b760fdc23548eb8d9e1b2c364802b2912508a15cc14923260ae242bd11f15fd15a6409866087932a9428142b987920524128861116920b7415c911307f6006c7b343c9a5ba0f24153911107920524151829f054e3d1c06581a10ad2094429e923527aa0b722b4d11302920b8c1e4814905460a7c1538f470196068447582510232044491a856909521a5c9ea85031852443c1d1940b0c46215c3cd4655934207c44ff46238caa3c822b4c4d5251d11ae80f861e87934b740a4839d034650741e4838c87e71d1c67c813c8793298c0a4c149037a0fcc2b48149067209446b5853d022e1a14a3f83c91dae1a0c33d8623072e0e6c0158ca908d535ae92690cd137915a61f9903b02910fce1cd814907e60ce408643f382920fcc1ef82510ad2147c19c91f887e705241f9833904a235ac0de853c9ad7) (q (ReplayFast.packedGroup 6 0x2b7c52783e91c824ee473d945902962c62039c47d00e6121c247ccbd00e61b74288848f15f6293c5828b2502122de430192bf0ff9123e2478a8119c233dc08485c3092d123e0f382c7091e34542e18daf092d123e16383bd0bce1ff43bb8cca890f1a542b588a10cb501ce36e851108fa1b2465e84870e8601cc717848f25b625d45014743890e1b7465e851108fa0a8c57192d5044a1d0c9dc8a0325b6296e35e81e7228a1b8c9ad814b2865280e3718c628e87123c3a192db12eb1af40f386f7077a1eda243c1bd0a221b742439185197a25d457d8a8118b233840f38d4f110e2da24bac74312ea079c4b34975855e1bdc7bf8ca7077a184c6884743858e2b7c5398c5b03ce0ef4832448788fa057615192d480e74b541c8808b00e6024424383771e521a2c3a1815d210921966c58e8b043238ea3b1c1291e52111a31ac56b095635140928aa512e914468e6934b08fa05241f485110a5616247dd45119d660a8c31a85108cdb3acc333c6452281196e1518ae307d239049b68e7b10ca207a31ac697170a3b5442b8ee504b6462c31a81b7037e30c2288c3e915c60a8c0a481bd0c263acc32d8d010a21121e11c877106b6484424391688a2351dc2aa90f088fb1b7450186dd197a32dc0b78bb525ba296c34a851105421b8c23e8573015a3ab46318f9f1a9511f665b8cbd176a1b745a6851105421b8c96d8a9100fe199c3fe87630eee4c54927847c8ccf1b8c5a691a71a46351c30991948a2306f40b78bb525ba32f436e8a5b0ad632dc5a6897f0e9a20b428887fd0eee0b4416c8667020e1afc28284dd17a24c4473593650cd92f464378a888a234a748d385e70bc20ed41dc866323ae1afc28290d71e5a14445e88cd8996f1b745da92dd13312da68d385e719e60eec3098cb694b745540de899914062d3452d8ccb0ee61fe42f38b69077a2c12665cdaf05b12da64608ca7077a184c7a24a5b96d2296c1de810920c92f4634a947d0ad622847a48d7514b92ed68e692b91f022ed436e8bd1197a05bc4bf861323fa1a6c54486bf105a1d345e387f50e9a348c5df4cbd8dba05bc51d4bb5837a2f4460686dd02de1af419f811f14763b845da4ca7877a0ee465e4c8d8d7a1b8c97390931a8e30e65a6917e97a34ae436e816f14763db44d94bb59b5e3eb25c9c44302b52d9689a837707392d8e03a80790ab92b6609c8804959b0aec8f08358957f011482347df9b3e02ac653869c8a231b74695851119b505be36e816f0fbd2ab63668e4095371b74544ca210a2227ca4b8c4a3264d21f626492b51c0624ea3b4c0c922a51d9e344938328fd143e34486831ba50dce8d6936516020dca0b7c6190d7a043428782a302dd1d0625483cd176a1a720b7c16f23991a761ee83cd255514669c7822882df2a24287854b1eae08842b5912302de1414349860d03da4e9c4b8908d2751143e35e810d1512299c287860d10f9143e544816f14ce08847ab86bd0e8214646ae869d0ece172428785ea8d3b1ae436682bb0d3a4e443b447418c1a299c544856b1a02019c3a04a89a02605be35e810d02dd1ba62b98017022a31aa0b7c60d02dd1a7636682bb06ea4c3c175867d11390bae15d8375235a1ba470c416fa39a0bac0b78a6707321a721b9d399061d0bae0b782a3044205bc1758373175e0a7c2f58203073201821b9c39b02dd0bae8e6912515124d140b780e507360e64a158a67258e3d5c891822105ca1a4c14f885700d2080c9fb86dd115e407c2dd90bd212a428c8af82eb19d60dcc8174a8982de299c11091ad281250ac97d416f8c1a05ba287d21b07ba0f3435b85c90d2633ec91693f715b2143c12281de92eb04947c747418d261b4c42b938f15b1077e15e81de848f0fd401442458d6e45f43748247048a46dc0ed80c9295213e4897416fa03205bc533874110fb1d9c1308693230e1a0c25b484f857a080a3b4c2bb06ea37048d69365202a46c40b387690a762f423b4c56505764f6435c81ed1da60c64996929b199907b625490af241207b23a0ca670e821d9ea0e9113169d1d060b7856b0d26299c3a08d0100ce2b64369474199522a6a34ece4127724e3c015430990de3284254851f03db4fbc5da811a82df05bc35e810c82df05bc533822103da096c18482608ccb0dd489b43098e820c2433e84b7981e17aa0f6c6bd044212dc332816f03d919961ba839c896f05bc25b8a670442199415d8375235a4d9480a8c77063219f42f5942b1dc512de0b78a67044212dc34e825b0e832ebca0e82488d3b1af41108a6702de12dc0f6c53d1eae299c5d78247243207b2332c6bd02de14f418d8a67175e091c0f6ca67071e3fe47ab811f0bba3b1449180011f6a3f1c7e6803703a2099406882970ed21d9c3a0921703da02044848974896f1ae43328261061346b411a83091b820dd415d869304f6407418c84b7010e439a332c6b926ca46b41ba82bb0dd20c649cc84b1280a3b8a0b7c6bd11ce199453382210d2617ac33e85cf109e05bc9a4825a82df299c54486650d2608842f5867d0b9e213c1238f57023e21f400b80a1221a1a740b78e1290fb2a2433286930442299c2f5867d109e3d5c08f85eb0b9a173c7fc8d0100ce012c43e8028909f0c242d146658d7a239c83a884f1eae381c33291252856299c1108d0100d21a4c34e85a3048d2a2634988568d3b) (ReplayFast.packedGroup 6 0x18942f387f30ff6487c3e583071ff60cc44a5894f129252944b14307a2924b84788879916922a5c28286b30d2213c42769061236e40fc1838dff20ae4f3436c8d16860f0e3c172839d20960c1c41a9036966b4524970861d0a6a2e7c59a87991c5d2e7e30e92e10c222d3c3cc944716bf25744ac896112a610344aa4b4f8bba2d7a558c99503d22ac2427cb4f0636213a0fdc6b30d2207ec187484f8d6650748898dff1e560c4c1878611109d29d64a589571252254c4b1810914e92df6827821d1e292d3ea0e91130c222da45a74b358bba2cd436f8ee096d31b240f986110c3a07725afcb350dbe49225a6d04b043a3c424b4c96916992d5e4aa83bd12ad2d368198f0d1e1125a610b820d04363c624a1c9431292079c4b44b3f9486074c4a242eb96be1ae41754b0d857e2d5a3c1c6df1b5d0cc6198878317f507ce15d837503e64d92582c379145d1a869f78bc287ab1484350811507aa51fa57dc52d22910c260de8afb06112b16344868d18f92a963fa91a68593128462f92b505921f243fc85e2881b0ee4206887294c336241f184de83a707a40e94a5b8bae3c02528cca72889293e93a8c0885430abc150497f8ae211a24a1c1e927f124b615d85d2917317749b0488f8d9230c22a2c4b50a891ba604886e88fef48643e9c31b1c191df650186608537032c14d93be8e9f0dd487646db920a025c0e140c5818a031c32e46a199162ca232cc4370fe1145621b8c9c897b107480b42c39cea04f41618358886f47340de821f8dba1b6c10f43778d92194484e42fd90921a6a150c5c10fa5087e3f886dd043e1a844d9421f85c6087c15081490d7a1b7417e86e325ce3e4458f8d3305463acc32286131a8e170458689e51aa620042b483770f6e1d3c63143779d66194c43b823906ee4a0217ec2e3043e0a8434b86dd0ada4dc4803843705f911ae1e7888e886f1a5c9b888570292401c7f9856d0cda3acc4188613120a1afc2828c851a7e447c6d094891c450bf654c851521c1087e21b82a102921b7437192e70c262df458f8d4703ca170495081f105fa1fcc10f87ff051a29644f2443785420b8c9b881490d2e3e44867846b0396107421b446b8d0e184c761804505c10a8636e82a108d612f437192e729422c7a25ec6dd16d211ae17184bd0ae21a5415086dd0d7a11ac8c388a110ae1df432c82ad0d4215c42e182a30cda19845718773103a191411293ab076a1fda32cc695230e4cd442b857111423014538865918691df699a86bd14c22e7c5f2865982960cfc708446b8cb212f415086dd05c64f1c2358b3f1f3e301232cc2e3097a0a8436e8b39278e2e7c1138ac51dc23d4c9e88806897b12f49a582a10dba309ca508b04897b4d2c15086dd097a196453844bd8dba26cc15686a10b864fac48487730eda1fe425e86f08cb35284527446b855a52849bb8ab485431b7417182a10ae211ac54c93c70d2a1af46348d530a2b1b4c42b877d029634f2235c46b05430a8432c851524ed21d6364856d10921b4c33c86751979145636e82e305d221dc34d88750d7a1b8c3db8b4d286632242508613163e3df428a487594e24c344848c268d37159c22093730cee19d42ac8e95203606ac96183008cb30a844ca86bd21260ba643b8abf1d650a86150887505d24fcc17193c70dba0b8c64686e30ba219449038c6325b6406c1128a5a85d30a841718875278e0ba42b886dd0d36321422781bf1d6e121413c9135211219846228b870cb20ab40f48f7f1ab11a6e282851f0d361afc416874d12fd21d6150899508d71a5423582e285430a849ac86dd12862d32150c2a10dba25fc36e874d03d220b44d986a1055a1afc7bf8a410c263e92150c2a10d9a0b8c8678675109215b436e8995268622e443a8be5125a141476f85bd089e2a92496cbd30d7e20b43e28daf228521d64248abf19950a8643a892d0dba4b9c15086a10e9a20b435f89438d7a32343098c88925b4d6443ac8750dba2664509847d297e184c5208c39136521d64a182e30ada0ba436e8a6110ea20b449686a10d7e14142de9089053e0a9c13c8eb690eb1dbc3a6892310ea2942447d0d1111d19b6151866c99af06dc7274ccb836e21242b691970cc23adc21c91348ee3110409487710d12335a65ec2391d723ca41bbd1cf06ed32de1dd8fa0957f06dc6c9476390ee3acc0fa8653037e00320d4d2d5035207e47ca41a98352532c345801b0ec5161655f8b548a8716142a14511877a131a0d4c3912996421475c92d50a22005c0d4816b168e3ca42ca8443249531660a59458987b079412b4c318ba23b2a5e8c53f21b90b8e17187f08bbf0ab42ef4bb5a6b20cb49e54b7987721bda5b4c6e317d52d3635e86e311de1edc61e890885c70b8c592c07325ba48624fec9fd14160edc4f54b19a69e33e257dc52b0ad61ae48eb91d5194242bc1e3811b004600740798601195e2a962cc8fdc85c72a94039831b07d2162417190ba954b01cc7c090ba95231374904945d09b52a063088d688fbf1b243ef455f8aca157a53bc31f14ed29ce01292ba940746ac70741df8baa077a3c0c4ad0f0125d636586c9223e08a23a1c4a92549196e2428e928c071b247ae4517a48e3d7a240c277090103e602280f88a23037c9a8448f8aca45cc88444878dba36ba23ec517121101ce8e681bd0dba11f42478aad00e6)))) (q (q (ReplayFast.packedGroup 6 0x97214dd2dd193504963e98125053605346bd861b06550a8608f831285370a8414d8124862728046eb849085373fd40a6861906250496150812506360a6c461832b03ea06fc0db88131d650a6e092851905420c6c2a2832b021a07d415181bf036e0a6c7598261091a13a42f48e8f190a428429c45458c2e1466150814d063635ec18991490d22230c51d8a1910ae16ec2dc92e10da629f451244e9a5f6096c0558664899f2c047f383568097012c2f544c3890e375a1b9c6b919f62b64014436d82720c1c657820286534fbc48f4313a47228e2184c6cb0ace35ca183c6b91619049690c8125060e185c1954125824a0c4c4738306824b04943068306824b049418d82a10612047c1898dd7060e06fc17581bf0d2615b430c806728a909fe47080ca82fb0afc2a24125860e0c4c1508125037e0bac2b6861914ba3ada092c2a10ad60c1c34981bf0c32019c194860902fa5064092417d8d261b4c36486cb0a310496183869306260a842b581b7037e186403383290c120db418d93a512fa05f4267900911c60c3c08d8b01004618f44878203024a086c10e8f1f019216ac827417d85420c1c0df861900ce06dc2b583130cc205f48848d3f0b563d8a0bec1bf036e15ac9d285b902fa25a478f827f19ad0db64be8a4d211a2be2194c1bf07ae072c9fa92208627185c183c307029a35ea183c14d14720a840de82a115f6053445a811f22921a4497085bb28a90bae4be8a01023e375c04f8f5112890a865da82eb054228ca175c2a114890b2694987668543053430b845a8097012c769417d96fa086c10b8f30829b0c6c706814d0fee219c0be41f79df6179a0f9c3730d6e47a20bec17d0fee05344cb417d83ee053419587f70bba0c6c0f982a303ea06f40db81bf06ea0dec0658eb30ec6191432b848d04c2187c03d93111bae05f40f389c714864f3c410417d949a2c8c8a0873b02f907ce0fb814d06561fdc18d82a103ce07cc16481bd023e375c6de82eb138e22849b283750b46158c0cf8b41002e0094447837285d728442ee882111f61dd433485c10f96131c51f8d2d0c2627c20f9c1bd03e50b268c281f683e725f417581f285431fdc0a6896483ef05343fb94ae83e72cfc4e3414d829a030405f801d003e1acc18d81f305663c2c0fb82a1118604fc1c483128543007ca0b81f783ee4e7a0f9c14d016e005402f80c1017e008400e801f0d661a442ee831b05920a84461813f0d8e14c429683e510aa07cc1b683bb115a184410181fb140625a20f9c14d05920a8418d86b30d8e14b442a88c3017e007409f80c100f2007c3a781bd10ee18440f982030f2e1932150c14d016e02fc0e4814d0186008418d82a1117618441fd42a1a2920a8444b42c990860532106c6e113050536106814d0d22215a0a6c31b0d660834363852d0a62230c34886111c1a0534164830706520db68cc89ca865306f497085bb0da6047c87e876a860f4ab428283bb26fe130c3e487c30ff21f3c18385f1109e0ca44c584e913250ca61948d4313b10c1e0de92e10b761b4c756811f24de1daa0f9c31b11861acc36386111c1a4ab4298850506da1b340f985f1109e0c1ca6b436da55a1a941b683bb0bc62ee21b6c5dd09861f243fc88c106da350c5b846a5860e26142f1c96b13da27cc4db85c125421a8c157918c860f0eec26187c90f861fe43e788c1060e178c2e08978860f3bf40f3883509d22cc2164c31b0d66083446186c70a5a1844706814d0a0a1a444c68a070e9e0b2415181bd036e06fc97085b90b761b4c8d2829b1952205a164c6db060e0b242518a04860f2cbc5e48bcf17a64a843e884e8859328344dc8a13055e0c1c8c7414d8636083446186b30c2227ec0a686c70a62141443e85f112a6258443683bb0b821a9426182c90f862aec3e784e890fb1acc363852d0a62141443e81bd0ec629d243ec6110a5a14c42828953037a0eec43e87c90ff23e4c5608fa3155d27ee18d86b30d8e14b44ab498d93120ca44e746db83ce341a2f8c95b131a0ca44e9433183ce16c2106c31b1c1a08320fbc2b30d66052445d861503ed083630e8331041a17c418d86b30d8e184428281f50e9e2bcc36d8a17131e17740f38a09137e2c644fd8d9516de24f49ef8a22942f285c52989848db70df41bd82a31d662ac436d826095633acc3298a979d360fa2529c6df17a62fcc1dd8f930ff61f2c26492b51b5e4f7c5f24a1783ce3ba436f8a411392284c8d382af07763d3c3fd89470f964f7c95a8a2a8e9f1b340f945f186363834150c6b3063617c4198831b0d661844363850516924ee43a792e1152e0a8450b8bea854316841508bbf17e62f6c5eb840d14a6390c5e342a193e6290451089c9054228aa54bc31b16924ee436f898f142f28bc4df8a1718f63e5c51146a58d461a94585486d92ce213e6098998906b4f6c59b46d99fb6103c3e44625932a079c55845f18a5e1b1a106c20d0be236ac4ea45f18dce08349d84331a18a25744ea8329131d07de0fb8fe723b6416a0fbc313062207dc80443078d461a9467e420da5ba187418d8611109e2da48a4850525c22cd45a48307041a1e64a2384f5066237fc14f81fa866317741ef8b191699083677081e5041a079c59b8995165a2cbc2f8886d10010c1e18d8b3516924524970861d152e17741c787f705ca2d3c3cc944707be) (ReplayFast.packedGroup 6 0x41e213ac887249d08a60928437159d063e15781e9253a089c7a988450fe60a3418d921f29360e72095c18f044a04aa082d3c90c9e2f7403e810480a350445a14037824a2202005c6cd0d92002c9b686d50d961a0c228824b0bd60f441e593b528b21e643d88051045209843af88af006e462c40a88c514aa065c13a422984b229649728a5480171a0c36586c904be17ac12d800b04511b5630b939a8ca71b349ce915c8c933ab45fc86d2888b059c22246398f964d020c1c183114118b66de86d28a2304944d844b382920ce445d42ff8b7a1b3ca5e851108060bfc25945118152100c32444c7818a34040e044b388060e1a1c8d22f19a506a664282e3035107ce87e89e283d70e5c1a141a98c7216f42b1856f1ec63214322865309661b540f58a9319e22fb469b8d0d094204243ed84c7116201ec3e487cd16fe097c406873f044a45343168c65035235420f5cc851ec616f42b786390ca612cc36a85630c8a07ac4548be3178a216c4ca8abf06560d0c0f941eb990a3d8c2de856f0c72194c25986d507be158c32281eb06560e440f3834320a50e4657c8b03149a2c5c08487b309421f6c2888add00f62acc3e4839104be20349438b2283d716f42b78f63037e047c6eb80671f623f947f08fe31dea079c0f58434896718e42de86cf297a0bfa0fbc10903ed0bfe14092e524fe1ac401284b30a06068417f813c8ca7183431c8d570c7219262f585cd25c918e6642848b05c618e432f826104b61874309841b050a2c0474d81b706861f0a31cc5bd0ac632147b1856f0152437430482e30c3a0a822c8c55727b9133e26b8c50888700646f9443b80de373a1edc53f0b410a9e0ac83da847f14f48668fd683e7047c1ef82e30daa375c7e94159a6ca46b411e823f0c6e056433082a717b905660ac91ad047e18e41ba93b308860e6c0f94159a35a08fc11e82bb20624d943a7812502b2133c21d80730a9b06f4a5744cf8372032a11fc2bb20624d9411f8159099e06e418044cf847e1b243a781250c7619d489692d700e652ba11fd1ad047e0aeca3e84cf2972211c427936506ea1d3c1a286c9024a0b9432986750cfa2d1403086d306321fdc9cc84e50a7e4ee49b9854d023e01cc28c8dd71f5e3ee47db88f90c921642329d1ad047e0aeca3e84cf2972211c427823d20624d943a781250c76194c42a8165277244d40658abf1d36038408f929900e614646eb8fa91dd63eac1098b2690ab46b411f82bb28fa133c9b2837527320c6435c88550ca646b411e8bdd26c92156329947d017205ac0128400909f172c427947d0c76194c39885ea909f46b431b884f07361982427c6c9203e172c42391ad047a08fc15d903129724d941ba839d054e067c0c1830116ca489c13c8b9303e5211e1998a6290874a648779116906b006c01386cd0d9220d48da802b115e2b4241ac6cd11ca018c05e916111d52086a6a8125133d112e08493e305ad040e2e58bad047202ac225810320d517862f08bb702924bc46364813866a055a3e9c4cd03e9178666485e10fa50d261b583488bc3178430b8cc08fef0aec80a8acc8bc317840f38aee8bc31fdc2f08c551042401466145e18fee20846648cc30b8220d4662864715de079c2f088070fe608943ff913f183246b440948359992204c5778cc90fa62084661815d16b64a843fe877719da1d3c60c47f78fee2bba410ccc90dba184466348138dc231b23fbc125063e30623e9c6dd198d1c764c0871d12951f46a3185bc8f9f052c93c47c383be25923b3c125281d1d8e4d9873b8dbe26a2374ca4706d6271a266c34102920cfa257c267041643ea192c125064a3122122c8b915ca2ea40f18b5083ff31bc88641df92d231e2096c04716a9030606086590d7a04b49cf8cf4825b077c32c812500e604b40608659024a1af41a18c9b0ae61a5496b88a110ae1a1444086e9117a4432096c6bd03be19640928073068615cc34a86e5117238b436940c1818217740ef81150c26313a060c5730182136c08bc6851c5d030608b81df0cb2177435e8b2506860304309812c81831a5408a810f099a091401080c1018607fa096c1150cb2049408b86bd03be13345928343095e043c34a8c6100521a5408b86bd068612bc1fa92d7025912be309920a848b1b346e0892c83ff13340ff94170a5648041fc41ff821e045434a87a919f600a476581ff212e339c52b41dfa772077c76b873b1c86447c3098b6d221a3dca0efc73b0cb2447c61093e70ae6408c25786850d2a2db43e3824503bd1cee3648e2e8e6b3cdc79e85411e091b6e34b88a0884f109c68c8d268253421434581288d4b0f4408646698cf20d7232ec3850055195e8a783f88c9b1a4c86745f192fa089c4e345e388ee114c41244279a32109a21fcad51bb1055e0a483410c22055a0c5c5630b1a1cd20abc14902ae1a1c0c586cd070a29bc015415782920d04362814902ae0d042f1880b24d5055e2f88157110a14d40a483410d2e168ca1891c50d1a0ad4605843e82af055c2f8463d829207122f8c14927920ffa2f1c69705b6168a167c017059d16e60b6875100cd168e36184fe8a8b0ffc1fe80bd28e514e6910816e8843108c2104519a95625f2274c67f15890c4e31b865c829b018c7338afc824b0c6c7068125029a210c433832d108d053630b8125029a218212ecedb248a)) (q (ReplayFast.packedGroup 6 0x12462585e90092312c1d183e11c96393463885fd07fa1ac43524121800a01241d1812083b30014024807501ea0e8c97c812182260482002d07d000a41fc0ec839306aa27a21b7c4e509ce0fe4244908086ab0d541d184d120fa0e8478d800520fe07641b78ffd0726014c72585af210212240d28f6f07f2443c27283d120420c3488586ff19a63e340c481c287a3012403a817f01ea4bac976435587423c6c83e800520fe07641b78ffd072612ec83c90d729661be48e0828f06a213941aa428fa9661c0c3e086ff0fae146c2f184e5051d0e860ec80531ab50e4e0298405081641e478d804900c50dbe0ec800520fe41f4029836f080a102c83c8f1b09a213640a6436f800a41fc83e81d906de0e4684085af13d10dbe72c90d722290d56186858d20410766002907f20fa0764209907921ae106c78d94b30e061f041a885e320f650c486e85f908a2420c23d882486a316bc2d0908083b300146da840320fa12ec029841b08263c6c83c90d715d600cca5990dd0aaa1bec83d8f9d0f420762002c4170009093e8f18f1a800b41f40028451049d0a3e52e907a800b41f426b9079000a12ec02989e91ab63c6c01994b30df21bec8e087a1077e003c1d0907b14ba52744f984e509ea42042c0812f1ff900160298407000a3c6a127c4d720f211641274273a966114c1d08f7b0df50996a068a1484a7168463d9080849f16247c641db84a610b20ecc3a1077d05a629e85731eb10516022818923e6052488e40e3a1be3c6a06dc4e92209033606994e3010502de23d84792106329484040af80a6017a01cc45900710216211805300cd0206345868109ae50d2029c0b72102036c05e80b901763a6c0728f8d20e602047de80af0e66014c125824f09e641bc810819703b609040ba80eb1ac9014e0578709017202ec05e8e9b1f1a038478d802d00a641f40668e551032021483c907b08a22402057c0b9017602f474d8f8d01c20dbc78d408180a602dc840858d2042065c05c80bb017a3a6c7c6806b01c23c6c01680e520e641f405b908108f2076406681df206a334435d82530df609ac1329217210641bc40c8085072241ea029c0b701b61a3483e853f0102014c810855b0ace03747c681751f7a03840729073015e01240ef903504c241e41298459154d02be06d853f0102014c81080dd1f1a05d47de80b725de05cc34586811c9639349624053908e036c040817306a241dc08080b902d20d5483780b72102067483e8479019a014c83980e31e3601341b78e5080a7036c0408173020202e40b4835520de01bc1a8907704e602dc840819d051a1f6c83e80b7210211e40ec8053005a077c7bc4081a0fa02dc840847901b6076406680dd1f1a03840728f1b20e602bc2d7907f028a0c0c7fe808128ce0f448104081805a01340358733235248bc385839319a20a3c04043d181ca41cc0708f1b03b213cc40d430381fa3b320a2c0b7210241f42d7907f01b6065c0cd819d20423ff483b8303028902be06e8f8d016e145c05783d08a2f033483e81d9016e420423c80dd1f1a193c1e0907901b6162c27285171ffa03f499b464f8fd21efc24d4517816e420405e87cc878311644118d8c816f145c83c80b7017a02ec91a907301723a6c7c680e11e36036c0ec907d19a61be43a986eb08a2115483d83a50b222eec81086210782206c0ba8fbd01ee012401481db206a47248374517816e02f405d923520e602e474d8f8d01c23c6c0ec907d08b2193a279c0db0d161a0434680bb1c96092c127851720dd036e42384f3016e02f406d80bb246a41cc0708f1b0dd70764327c3c11c8913ee23b907a89e7036c83e845520f6116483c84610797392c72686d281b741f405e8e4b1c9a420406d85af20fe105c1e586eb07fd0f2e20b84f309d6466a1e0c25320690e4622884590fd60e9483c436f83b20e4206dd07d210211e43f783c120f60eac1e58f8d01b6037c78d907304d6099438c908320de1ef43f5922f08c641e40ef836e879742043ed907d08f207640668de103b2334a1e0d07d08f2076427d87bd0f7648bc3d187ad242e0f0483980df01c6193c7c643c1a0fa09a4135826520ee420c83783c11f1a0f2c2178d8d0a7e15040b9900b20410f0606d8f1b2106076483e80a920f200cc229836f0742342c1e08219100d13ee0ec907d019a125422a84531f1a41e406f907304d613ea3f7c3d1108d1c660ec907d019a126a1e8d07d210211e40ec80cd017a01ac1e88ffd009e066c3d587190f721fbc24a845108b2115483c907b21ba14fc2c587cd89ca139c748907e87a301ac83e908108f2033405e80bb016e03847958f1b20e601343e68bf100ba40841e8907689f702a484143d181f63c6c016907303b241f40668cd30df61c0c90b87c109f60f423e6c1d920fa03343dc849509f73d3422c9083079702a483c41d9a0fa076483f840b0fb5076605e81d90bf203841e541d9817a392c72687cd0fee41e43988e910bda13ec27a8ffd01c20764072907283b30764423c0dd1f19076683e908304d60a34840819b009e11ec066806b11e612043f690770c9618847ad906f03be07623fbd07d080e1f6e0708f1a8f9b41f420180bd262e13bc83c83f9080e006c8868f1a8ebf45d481a46d589de0a02327ccd31e350f460428083049e05cc921906e87973c6c83e84070e62) (q (ReplayFast.packedGroup 6 0x13046c680390e12003c0984043821641fc83e80d3000a3ef401a8053074602bc83d845508ee020c066870d0806102c3e08f1b0932010c05a85af1ede4202057c3a3021641fc83e80051f7a00d403480af210216bc23c80cd17d2114478d90dd0086105495340af80d20e8c029801f1cce3c6a00fc079000a3ef401a8cd3003e114486e8591015d042e83e814f02fe034c0028fbd006a106427784f521023ff409080e90e4a485c8c88d8d0106042c83c84510976010c6be417f829e41f406980051f7a00d403d841914ba41ec22a847701061c14386879d0f82126420f85ad0832297483d907d20f211b4217853f0b4242042bd89f6829f41f40028fbd006a3c6c6f69079029e007c22a907b01eb03d40bf40afa04214fc057417f882229720a7d07d1e3637b483c80d3080601a41d1931720f62e0c84091f708aa1c2438691dd0f8212642d68121094e202a090c0051f7a139427a93891ff903d620e84e5000a3ef4034949d09ea42047fe819b1586442c37f8cd3083e3c6a034c40300a601a407a835480d3100c0299081029e01a4090414f88060e942418a5d02fe437429f8551029e41f20c4c60d10de0f7a0a7c4e5000a3ef40298479029e3ff462b8493025e3e340c08e8e829f100c00284f5029e42bc02183e082ff100c52e84e50906014c231907d1f1a034c23c812f1ffa01a40a7412f80d600147de805301d2066c8f2826317b9048678d80f50806297427280051f7a00bc810812108a2118c83e814f1f1a034c7fe817503b2020a090d16b21ba4bbc30683de81eb100ca4e81b520fd02be0028fbd02ea03ac37c86fb02e2485c0a880051f7a05d40298197032a420483b848510e248ec090405780a602bc733907d015e0e8c2098a5d20f6039c1fc8489210201c49fd908308ea202c2f68f1b01ae00147de802f009a16b424090eb20ee1ef4917805703be03d47c68047256d03d670e855281cf114422a83e1008e3e32020c3a308260fe42449081018e202c83e8f1b1c96393483f840b0bc2139c0208ffc815f02bc83c85ad20fa021478d80b720f6038e20b8a5c816f52cc96685e2815f00147de907920fa41fc20284c10b5a02bc78d94b3051e1c0c3e085e320f6184ca1840afa0f241f483f8405000a3ef4260841b13c501062fe85f51a35001600280af01c641e40208ffd01e641f40c8812f21c63c6c05b8ec71f19010683e80411e36039c07a902101c641e47258e4d031252cc23d86f92106470430384e50619039e0719079034241fc02980e7080610246ad8f1a81cf00147258e4d01ce169484040e782fe40840d0907f000a16b402984e71e0e1cb488587d90dfe146c25d824f015e00140298e4d19a63e34073855482ff038c0d080af0b1a397c86b8a63023d04be8eb909081cf401c09140e3800a038c2b684d90746104c6a440e38092014c071907d025e3e3407383a3009206840578005016e114422a907b00f2120c7cd90dd08261cc497c8d7907f21ad441740b7834241fc2058cd30e061f0437d9217019e00142d6849508ee41ec03c875f016e41ca097c1a120fe41f40978f1b01ae102c0bf87bd245e51c481a412f882a477a073c3a3034241fc02980e701e603d47fe9021032609247c6841306de04bc39687c102fe0d560348f1a82ff02bc83e80530aaa068483f80050b5a035c205817e84930e8c20980f31ffa03d4810819301ce068483f836f025e442c37f91df1e36334c0dac40b20f9068605780051c9639340d08417036a41e402484d707464be46258d4901ee15b462694cd0b92410a0dad07d082e014c8f18f1b031211e423b9081293a41ea0d0c00500a602bc2aa856d034214ac28f84d7157906860028053015e15542b68e4d251e047a0c4c0af000a16b40c894b3259a2092057c0af03123e320bfc45108c613ec24a4121a0de2dd483940afa4e63c6c01680af20f201240b9800502fe06d40de902102423ff484888b720fa053c00f845108aa437483d414fa0fa3c6c20584f520fd048607681931e36033c026806b20fa053c8e08121025e11dc272907b082629720a7d07d1e3600b406787050df247dc0418cd320f61144201840b074a41fc8d78a5c8243064c8e081710f562fec0a7826306d20b941a2838320ed02be0b98053049e37b483e401f99a6033c6f34005800a41e4209801e800b014c12481212102001483f907d015e3ff400f8f0722161bfca59841b1e3502be02981a123c602ba090d27302410766742830c8243014c0d2907d015f3c6c09081c280830104057419180a6114422c85551f19055630a8e08800b41f400f8005083a41e2002c00524e63c6a002c00500a6013406b94b30df247040b881210e22047c0e281c3210206440d0819f034611e47fe902106be41dc18680ed17f62fc41b489bf0af60552090c1730312076200fc00500a6007c83c81211ab63c6c29a84e520fa52cc37c91c109ea3ff41868249a04205fc99e41d99bda3e32090d07f000a433493f907f000a221200fc049000a392c7268c4b07460f8422881d92042007c97c802301ce03dc0798ffd024217248218c710d5e32e4299412183260e8c8b583fd07f63dbc6ab862720f61394064847521020c342a08725237a1eb40aa8433068a0924425401f800a01241d18c4b0242007c00e860d122104861aa81208727212c4f74355800a) (ReplayFast.packedGroup 6 0x1fd431488830ae2262204cc07b131d021636f898e810718744c2407b8dbe2662034c6171169015e7db8fc3041e3be2029c575012e04ac82c40518636015c02880530e8e0b9c56486e115a5015e029831b00ae4954034805100a6001c84382151e8501a618d8a6280af49cc108405186360142029c31b00a60146028804680a70c6c192879106360c9402b8053286e01a4694825b00f501a6029843f00d250dc0eb835680f72a7454f831d154501a618d83251eca0812029c3250636015c029821d0436413202bcf652611014e18d80531eca081410380190176187403140539e5e085c789405194c60e12023d40f0e3901060d19494800b171c3238004807318740a440358826202a00fc9771322078c4af400f8ada0b8a002c22705620d22001c003000a104c83c4005803e41fc0018403000a3ef40348f1b005e003c83d84c104e641f200fc417000701a478d800320f2400401c9081003e000c83c80691e3600d4090910b0dfe01ea01ac01f000641e40028fbd20fe432401a4039803e000c83c80691e3600147de84ef09ee41fc26f8038803f41f4007907b000641e40348f1b080e52cc05b86f90df616b43ce801f085e15f4840400380d2000c27280410746000c27283f927f6202c7258e4d008e0c0c06d9170808f122484080691e3641f406b908308ea17b40028fbd005e003c83d80711ffa066c028804720e609ac0ef91ba80a301a478d80d72106003c83d807120de212c13888f30fda192a023d083091242040348f1b01ae17b4026800f20f601c4023848120ed011e06383991bfe096412e8a5f1851000e0028fbd00d23c6c026800f20f601c402980a9210611fc83e80d7008e000c98b84f521023ff409080e903361c948ee91f120e210ec90b826304d641dc837907307320aa4125825910323e32001c00320fa01a478d907f08160e4483e80691e3641fc2058051008e000c1d1800f20f6001402981a509ee27840e18b6b01cd0146023800300d23c6c83e80d7001e41ec054908308fe0e8c0028fbd005e014c228805120fe102c02c87030f82347424a90730b5e42040d284891ede333c740839280a301a478d907d01ae003c83d847f000a3ef4026807100a64c5c27a90811ffa0484074819b23ba47c4838843b04c609ac83b906f20e60e6443882a916da071a023c00320fa0e8c0348f1b07f21784244840b20fe14d40078ccd04a5000e05483a300d2003c7258e4d0106011c405805707f2010400185fd0bea0f6426580c301921a3c50e80511095011e041800f21de001443780830ada011c6258e4d203d020e2d680691e3641f406b800f20f602a4841847f000a3ef40178083091242045f4907f010a27dc8758f69024102160348f1b20fa003c83d80a9210611fc0028fbd005e16b45f4907f010612241d1845501ce3e3428f8ccd008e07541324083874600141fc81890e6101a6057841b000a3ef483c800f20f641f4229808520fe13042028069195a23942364069a0f2003c83d907d010a41fc20280051f7a00ec26087af0a7e114c864947510be0d446584043891a3e6201fc353226d007e3d683db085d004690785a0801f003c83e80e3002241e401f86f92966007c78d403f801e470427781212101007e0298f17001d0046007801101ea3e32008c00f083a011c029846301360e947268e2f07c1003e0078f8d02da00440219080802300440078f8d08ca0f2a008c485000a3ef4008902101d6003c7c6907f00a6007c83c803f013e0274426817300363c6c6b78605088e1c6c053853f1b3100fe00f9079001e3e34029824b00d2006c01f8bbb1e3640d4310827904c608cc83781d104561d5c917807ba96641f2034c01f20f20ec424280051f7a004481080eb001e3e3483f80531c96393404d81731ade1c6c0b8818d00d21c5c0af83b30a7e05440c981951ffa41dc6d3872280d3392c756401f9c961184756941e8023003c7c6807900a6007c84084850aae06ac065801102e64acc8d28017004a040404c8b331d7208c413e825a802341f483f800f1f1a007c84084850aae240c83c8405000a3ef4260803b0356014c03c80cb00d23ff40748d6f0e361c843a987a521ba1e7c22883bf002201ec0c08e6080f718841318345047a08b48374069803e42040d58557090a01e402980fb034e377415d837f1075007e0078f8d0302007c0078f8d20fa010c83f85af0af200147de8e7b08c6119483c9475098216f4543401f801e3e3483e8043007e41fc2d7847900f200147de805302e639ec228846320f200ec2608405003e12543de91dd0f461f549bd83bf078614747fe839f043e120c737850119f637da00fd07d20fe003c7c68173084a010c73d846320f210140028fbd007611448e885af08f2051c05280a301b241cc04182591ffa41bc81a84e703a2315c2528178801f01ec0219081034a014c13c84851e3641fc03c80050756007c81085570f3e003c0b98b4102d6469400b8101047a32fc082401f8756033c0028fbd02ea181400f806920f101ee057848300f641fc0028fbd20fa003c0b981752042067c0418ffd016a420447485570396169a05ac0d308f2139c09740af80a6399a041c19f26de43a407d8b470b79010e83f80051f7a3c6c017892720f900e620480358982278a007d07d01a600147de8035021641fc0219079080a))))) (q (q (q (ReplayFast.packedGroup 6 0x184430e821080bf08ac111895f00be2d5c4ab84c90f921fe4113807b2202311a02fc05f0456255410d895910de25743718965289215cc118421b84360c6c11582270466259403983428467017c1158955046625748b7852d0ad6217c4ad87d11fd610a44b18cd5046108ce111895f0c3a254c206822c843708cc10d89588467017c437895d1692358210dc05f045608a410d84e50446257c108861f043a3f5a10dc22701063f5c30e80a280bf089c02f80a30c3a089c02f80a304561844108c2270146084418d89550446257c4b085c114f6255c5a48b5f037a086a02fd2b912ca08ac4aa822700be047c118c2270446257c10d822d8c22258202fd2b912ca1a44113807b0446257c02f894912ce1b7c4ae856f0b2e3ab44a7817f12c5017ea6992b912ca08ac113807b0446257c02f895716ae311c15782ad129e1d3c4a6405f8ae604546b9808b12ce017c36f89bd0a5a2572115d4d312ce4ae44b286910456089c03d822312be1b7c4ae856d1142253c15782311292007c11682d10ee61fe430891a712c108c6348856d1142253c49483090da6256c30e9335029616e43aa422d844e01ec111895f03d24ae44b286910dbe25742b688a1129e08ac494831b118618744ac81d312a6258c2d8856912ad08aea6d81bd12b908a63089428844f089c0a494d2844f1874a144223806e185c3cd4221896601ea10ec52d0a5e2d7a10dc0e512b22a042b58af281cb259c0728963230a161a072c5c108a2259c34886210c8e039436f885712b9085e36486cb12c63414072421594f233b204cc099252908460928c72841b1b2c32941ef8ba2296a0d3c67d034d077e8a58a8a83b3049437741d784524ac20eac3ab09064c8c41441c783de40a20e0c3d30e8106d61458e0a8353475c3a141a78cea143a0d0c0311f0a12ba0cbcc1d13d600dc9694195898a17820c9c337169106467a583e8831311f45044175a18e2b8a068c4a907a900ee0f485c3055e089c927914519c61dcc3b6803b0e5e203490f931504aa18ac3178d9101a205d422b827708fe0654902417f855e07a492787730eda203490f8ef30dae488a0bcc375193505c61ba806082d305a40e2416b91ca486c23941658446493a0b1cfd50d8a3fb20b0c3b903ce412453b415f83ce2a920a8c6c51101053e3098a3e810714bc041852b295d0506850816e8263049421b8324813f452c21b40838dc6020a04cc0892715020e2958b3c80f7266403d808301322642041d34b132e18744c280852696265c34885dd0ada027a03dc07b131226644c3934d013226440a089930262262c041812f9fb64e844394099806e021203dc9990132261c0a7807a813326649ae861d130a02642b88695006e4d2c4cb809f8c22027c4c9407b930a266403d898f006e26440a0934b1326265c35185c110e61fcc09787ff15f617cc4c081f11295027e756809e829f18749ae4141a69618444cb4131810a26449a589970c3a261443987f30ffe1a8c2e0852712961b844c1914915e22602097c20d133104ae0ac8436824327948d08f928217185c47341058292531207ac9cf0dc2284a072c96712aa256c2a1896281032b9c52140618576407201bc617006e01841cd8343006e01841cd80e50d2633d4501885711ce16349e481c116f64c040d280810b762aa400586488103299c6428f63175e1612030c03701ca1a4c03080f519ea0b747b5941311ce36dc343808119bd03d601b869301ea280c072806111ce07040d283250c32019c44086d31c82003c08f8dd71fb2291a07ac65f006d018630c8149014618640a480610bd200dc0728e67054606f434988810da6193472085bb001e3d2c7038dd701ea3f5c7ea840b1de1018601b83990d26215c15181bd14ce17ac7b5942d0d06173432f80610c9a390422690e504420a8201bc60d14ce1a4c30c8105037e0484033810b001e2284330812b1f32487401b86d2825704141ce81218c3205245338693072e215c33080eb203e1a0c01585eb27ee118c6548e88821719840828619037e019c08582890f85042e533860d247d0416330860d0c32299c08684c681eb32d45ae8a7f00fe32ec07a8713177904062db82ff0cc103ee5009451128903d600b80250a9d03ae2dd85b70351039e9bc8f3281c70f5c1e7861e81b7011487840d38d2620e2044c56708be0222067c6112701033612286e1016f3bf45908b8103c62fba044c0cf01121b2c05b8567251e056c21e8b330cd2228200fc943003d02de2b3846f019e02dc04480d3019902262b3844117ee1d241f386410c7e11140b2868906021564044884281a7058433487c6819f1b2c7218567019e110405b80d30da619e49f2823b26d63e2c81e843906b247b46b9843d01c606fc33c93e50032036c1f286131fbd038e33c8f8b06b247b407191971935038e33c93e500321c5430983e501b7327c23940d38d96155c369869702b5033e2b386cb0da64a6433b8b07016e159c066c0dd1d6d02de2b386cb016e03340b186d303f2098412d808f1e461982066c0b70ace1b2c2ab84390da619e40fc8f8b06b20d748f6808f04c102de2b38b63016e159c36592650ab102de3b88f9102b502d6a0a942f028102be36f89b2814f375c97940a5824a3d9a023c125008d028e09290bb1676265a04fc9951322171c4cc86470d46027c40085ee813f) (ReplayFast.packedGroup 6 0x2740f881c71492307a122c5ed07f908ee3489447211e4f345d28000845b000419c807a841318744654197a67626f2000c61d029201ec10482c70d8e19fc7b2927f0c3a065c000888509be24fc097d3ef07f900060cb800100be079c30e8209058e04bc363867f037a460c11d811f1f5a3ec477584091041065e000805f03ce0824163812f0d8e19fc8a48197037a460c08f8fb4832f065c3b1400180be185c8a489ab045a0002119c1f1063e000a104d27f0c3a3d9440540eb87fa0ffc0138208800300047b28a2f1eca0de2000c6c70cfe00042b581bd04660b1c33d861d0c2e0e2c548400184660b1c363867b000201fe34886d3054603ac33040018d8e19ec34890cf04660b1c0de811f025e3d943048001128227fc03f8978847718740df8066846700e403d412f825e08cc3638681020e0b7c7b2860b037a2c12097c233025e1b1c340810705be19fc7b28d890c3a185c03d89ff12c227b40b08a36845b3d948a4822c84671b1c340810705be01ec0978f652292017c116c1f1063e000c14393090739065e18f81e720a904be11986c70d02041c16f86991eca49fc8a4861d0c2e04bc5c88b97156e2e345ca819704762e3a0cbc6c70d020b7c33f8ac7010904be30b861d020e1b1c33f8f6524fe45240978ac71b1226a44d689a51356065420689a0825f45244d186170c3a1b1c340810705be1a6433d8f6524fe452411683df134a042430b861d04661b1c34c8f65229204bc53681bd0e7504be084812f14ca065c60b81bd0b821cac60d412f821204bc53581bd0dbe30da097c509093e170409783bb1596103c85482cb103908b60849447149629b4534822d14ca08ee28483bb0db108ce3638681020e0b7c33d867f1eca49fc8a48c2d18822e6c30e8617183a30fc1198c27021204bc5389447184908ce5638d891352103461242318dbe2822116cb95021229aa0d2d1490c220a8c1f4817502da3d820bbc1250546098493985891102390a0a3c2510dba3b3c5449311034a2a24767814722b24c420a3cecf1536141486b83d328d6141486b822d0abe051c1da927710f61fec39e86dd23de1b742829109020e1b944ef8177037a251a116c5051d9e45e454d422ba4b626fa0e5c16d01c2399c0e542299dde2c2410c82131f51088e61d84370a0d0876358869705b62ffc319838b27a5085e1568778842b085c10a89b50dc2272210ac05f0c3a08744e086111386272436f89bf032a052403d821503ce26e48d385b10ffa26ec3bb88c314ee0cdc4cd4215842a270410ec21d0c2e271a10ec6e3006e26fa10ac215042f271c36e89c8842b01ec4e486df0dc226fc4da8afb0c22266c4e1805f0b8229dc0f3888c81331a841eb809912fd040609283371101011e0ca804702020b1c4a1933b02bb1e646b94101858e15b42b7856b0ac64d3c4b6892312de25cc44a87c90ff221cc3088978808f0b1c08081250c22017c0238175054616e44b441018d2204042b5852d02ba4b5c34284db2436017c0f3879882bb15ac2ee815d0a5a1a44163931f1521084689b831882bb14b430887811ede3212080c6910bba0b1c08092d70b2e4f342b7815d012e405c16786f518d505762ee8195269e0f7c99d88ac8203017c0ca81e70bba04040ae83df269e0b1c08f8fb102020b1c49886e11b5d057602f86910ada22840f3815d055e21141088937141e273c17e8a130f9e281a108c1e707761bda0aec9b9125e0eec10a4101858e047c34881950b72017c0f3815d02024e8c2b688a111021dac19b926f29422114157899a8203065402f869110ae16e415185dd269e0f7c45686d30422085449a893b0eb614140804211a69e079c4fa86f702c226e43a789a282bb017c0f386c9274605749a78211042a1bdc4dc4215821207ca108c6f7125d07ce0f382d9052618e43ba4195842e27bc36494bf13e21a4410889eb13e61b8436f89cb13d2052496b807b032a25ac8c293a31f2a057441089e303e62c644f387b3136d065610889f30dc2272c0a4807b0dbe27a44f594bf13e207a40ca899f043a230c308831b042a27b210ec9f3042e27bc36486df13d2390410b89ef297e27c410889f30c2227b42f086e11396052403d8195133e0ab436486910dbe27a496b89eb13c607cc24f87a6832b27cc37089cb042e27bc36494bf13e21a4436f89e925ae24cc0a4807b0e9e0cdc8a48afb136e230c28289e3055e065210dc717102d085e4f994d7042227ac02f940b0d22052403d81e71dd227a410b89b70d9a1d3c2cb8e41133e24cc4f182ad0895085e10889eb00be052403d81e71042365a108c617281503960058e4280bf50a4116805f0a0a0844363831b0456088c4af80e516ae255c4aa822700f617043c587f30ff61ff43e58777151e12fc16a894d2292534a108c22b0446257c0728b5712ae089c03d86990d5e1ac4359896112b225342e0849f0bbd0396a14861d0446257c30889610b8208ac072895916be085c901822b04622552072c22304562554a27823080bf017c083896701ca2564108886f0b0d08464b3805f044e2f9c36f895d0dc206f44a840e5a852088c4af822b12aa03944ab892b0b8208b2072c0e509ca50a4348805f020e08ac111895f0452258410e85c116d6085c33f868d0c3a13fa072d42900be08ac4aa822717ce08b411180e512bd017ea14822b00be)) (q (ReplayFast.packedGroup 6 0x3c9c26c81ed2522037201dc017221a12d415f8025003a008c35c91e7224a00ec3008a730912474c991800b1ee500ee19a803725bd0046020839c8003184430e933b0c2e187400086c300d2139404d8011110a26f402f833922921a440d285a30d164c1c8e283fd050250c41ff8f61004e009400d93ad106e02f40638395244e24343e3801f0075004600880eb0c2201a4272803481d7045c49f401180020ce4075809b0022017c03480fd01fe123c2728c7b0976137c34485eb02aa04dc09e415580f6079c22d413d9f6e3c548349061005e102486e906304e6419a09bc41b259103fe000833927de01a4272809b2226065c30a840081fb026c03484e5222603fa075c09b00d2139407585650b4103ae03484e5013603ac25585a081d7000419c80b50022136c07593c30abd03ae03484e50136168205ace6b2412325426e409b813615ac2de861d00d2139405a860f238902d604d856b0022187400081bd00d2139419c8a91095a366a04dc1bd0c22000419c811f0c3a004402f806909ca0c6c8a492c914ba0ffc075880b07fa02f400d809b016a01ec0ca862303e2523411640b58c1601ec0ca89ff135a283415683b70a12311a008c001067201ec008856d061235cc03484e5000216f422785ab072e12140154057831e085201dcfb5030e36ba008c61d007600440af813700be01a427280010672452444280570c2202d47da94c10c1607c40759038816b078c4918fcd0432082c77b93851f81015e308806909ca04dc44291492612152c4de806909ca35cc2b385a100ad00ee01d841b0b7100ee184801102be04dc03484e50b4201a427291490076183c30d888500ae50dc984825a80af017c03484e518f63fa201dc03b00be01a427280010672452407e80b503ce109c7f78057110a229430a8237040903f627288b52982079c07e8f7d0c1618544428c7b20d103f627284a31c062a0a01dc05f00d2139400083390636452401d80b503ce109c7f78ef900ae221410c861526123f3a05ac06909ca31ec7db403b916a530493781e7293d0046000815d026e03f42ba9149000201a427280b50d224904847815f00be0ce418d8011003e0854157924f0eda487c992813d093e00ec4bb884512f500ee10a845b249e1db490f93250eee0abc3378155007605fc43441558c2228f209eca0b12de283c428803a8023139409e8fb51f4e22142738fb7091205541d683ab0021057e09b80010672047c07e869102ba49cc18d806900be041c920813d0f32511a0aec39b1ee104f60f181e716362a848d18b6681fb01a427280fd0c36221209bce6502be18742b8805f00d24524348819502ba079c4d58ead027a04da0aec57102ca05720cbc06909ca506a0afc57109ba1a146b9413d8a1a28b4a508a30826f390c34289bd1116477a07ed0410c36065a07bc249287e35e409b406980be184403440dd88860fdc254811b003a03dc6389363040207544ba8ad1212d02768639307104d01a630e809d038e08a403481070d6245240af80dd289243247a580b9027a03f40d940dd82be081c00080690672452430594c102da45240f887b101ba1c8c87380172746026a0afc6b1000201a40b68207020e0ce48a482490c1601eca4681f10f6208ec400815f116a4a4480f85eb08ce303a11dc00106721ac408382490c16452403d948d0d5607c435880010672041c124860b00020ce430b88f5116901a6000839b00d104de11e8eb480d30fa408386b100020ce48a481370492248c03d80690ee64984a464137a2921c8c34891490d6208ec1208e7500ee041c0118017004a03f409b93e524be4d8c9a9866084831c8c0118025048a090211dc00106720c6c8a4824f1cea094c11d82150e46041c35881b31246094403d41b3896a009400b81b3219108ee07e82c50475094e1ae8fff06b5093e08386b100020ce418d8249124601ec128821504a60aac127940084a723c400042519a42093e3b980698ff201a2124c4a9219238d428140698c164a840344207a292081a114d1490452081e1028207004e091606483fa8453071c358809d00020ce48a48245041208a2122d3ef023e0fec7b784a9079108f600b801b047733fc09e422984520002116c49108da1952114c39b0451085e20581948413019c88680bd18dd071e0008339063645242f08a1b00f6269435581f10412085c0e385451016188a0e3c361134a431c9838a2106ae071a104c001013a24e419c807b020e042450283fd1016247a0e3c36b042906ce91b85e914c1059690d91df09c50276000833922920274308816517b230ac11d8ce50c3a178430b81611a49059604e823b0c3a452400081bd1196071c30b944f0c2206cc19c81b907f607740648207041205947b04209873600020e3c61d0c2208f20b2c513042a28dc51e818f12f1027630e809c819f05b4130409d845a08ec04e85ed047a08240d98617289e0f7c00083390636452497281b9019e19841468195003e08543118165038e1024205905c847b06cc00091490d2208f43e392e507f645ac33080c70c760e541618f00847b06cc0dcd2e51d6506ce3588001067245243488021004a006c41a83f11c520b146b981b30f8e06341f441b3a2d61c7c11e81b903650276122801b221a45242f68027040a00842f0823b07fe48a440581bd017a2ca47598623110a) (q (ReplayFast.packedGroup 6 0x3612025c22b131d0106366865c807f390c01f901f289900fe209861d002a0fbc6da933315d60104967825f218e012c2d9852121ae0d0401f811907d60b7201fd0dd259e0b8c01f404b854601066da93330b12098201fc32b067a28fc7ce8af9178a08cc611401d837a0d0a00ac03f002a104c5754015807e018402585211b6a010401d86b90952021c26d9209078e007408b8e0d0116227400a80e30baa449c790408b8d721b34365858518124fdc117802b05220bdc98e4015807636d400a80410d7212a434a80eb1139021e01f80611b6a0054020803b0d7212a434a86cf0aca227406e82c107de0ebc2ed406188264cca025c03f0a4236d400a804100761ae425486950096018444e808701362dac07540878d2a00ec03086b9007e0104254804b002a227478e92dd0d52034493a8ae280c34b7401f85211b6a010401d86b9024a12a434186cb0d9e16cc91b84db24124fdc08b802b021e022c1be837b04fe26bc8f1806080970fbc01fc04b002a025409284a9007e1b3c27080870166098473480b08167049404388e50163523c4404087854609844728b532136220201fc04b012a00fc12d82a310de326a01fc5b30162010444e85f709521a546308095009621bc01d803f22f6021c12c8b5502f21ae418c831102764c0a043c041009621bc04a803b0d72098404880870166439c18c40b38cca326a01fc6b9027205f401f83188163005404a861e8097005404a804100761ae42548695009603b400c801b0162011412f8b5502a64f642ed80b326520c64332834281db03f402080ed113a005401d84a90d2a03fc88285da81ff012c02080ed113a03f434a85d51eee3c0207ec04101da1ae434a8e2881db012c03180fd00760b9427286cd0f3222b43ca803d009e03fc013839f16aa45b48f5875511ee03b439286ed039e07443d8928d0fb903fe36580ff023643dc01580430229046e36586b911fe447c08ad22b115e207a07fc795024a220436582e509ca17b488f802b05ea467c3d888af0eaa073c40f82670e8903f62d98015008212a426b8bf5074615e42448f6f07c6038c3658975212e205412d828325fe06c477640e389521a5444e85d30f520072025c5b3002a0254020803b0d72049425486950272012c024806300c22ffc2e980e307c50186365911f00c1037606e858480c322048c0802a8097012c08a80632006025403087e7028a0982030c1251a3d012e8eb813b012a00ec025858f00c200640228b5502f2387a069c571089101868eb81390c7a046a025c13900821ae425486950d96159486b84f10e521564476804b0236304417b8e0c8097010401d80b11e050056020803b0d721a5407e889d0b9e173400a85b3009604e417d918125560b24069804516aa3f2403040d3808203f444e85b3009604e434e85cd25563284164801523020bec09d85cf00761ae47c78061025a2d52025c04101fa227430c92910096134c80f404b808212a407e80d3113a012c17085b3002a173c04a803b0d720c847c7834304f62b8c0b882108097010407e889d0c324a4426a901e802b186407f856b0ae600540bb81c4802b010407e889d0b9e12a406985cd0d2a1ae4402813901fe15ac00a83730b721a742b9813b009604b604381c2802b005463340ffa03e03f63678ee70d06238c04a804101fe002c88680fd0b122bfa07fc00b0d9600ec1d5844c81fb0494440802b05c207aa04ac03b0a46025407e83d7079a0f4c07f86cb1692183c9fb802b05ee455a07fc0fd012a148c02084a901a616cc0e040fd81fa512429184a92412025401d80ff022e04b43658137012e447c651413788261d62096c0fd1ae5045e00e811a81ff148c8d940fd812a010401d86b909521a5436785710ae622745ff910501d7176c06ec019149d02562918041007612a49fe94431082432486b86cf23662d2444e84430652161404a85f50d51025635c80d30c3609ec780929700c1010601d82bb057a010404a80dd0a461484650812d16aa01140488169283a2d0c5714095812a2d5206ec4a9241215cc09685852191010615f82bd05661a1c34a80410052037443792d727dd03763438e43057600ec717941d16863022020c04110ee505a020c6871c8100ee0758041057e00ec06e86c91c5e046a075c0dd022a011465083e9038903769dc804101ba1a2c254829921ba18ec05480410d1612a406e829921ba18ec00d8aed219103763648e2f10de071402082bd057e16cc01480dd1f36026c3ef81932195018e472875100c5037602082bd057e16cc014809b0fbe245c29182470c3d026e1e393328083010429185210135010606e804110de12a45b581c481bb010407590c908260372075c52101bb064c04dc2010d9239e444e404181361ae402084a90d2a16cc7a38ca1022a071204dc0410d7212a434a85b31e8e01141f440418d9222742ec82010d7204e4087801d013607bc02086b90351026e34a84d51d59010613d8318807700ec36484a91136175c2ec85b323cd00ee4378295273e326a00ec413096a009400b801d00461ae4886803b284a50fc41f8695022215c430081ed111e122402086cd12ea425c9918ad080831a54088857103da12d415f91048077005c88684b502720afc01286b9024a1a4c01d8caf060e2204069830a80771a4c00b910d0272009435c803b023e) (ReplayFast.packedGroup 6 0x290c5d18a11095618d4781865b0b26165445192630169015e9f089dd00d6290c002807b00c602c44be80371472023402b40638ada001403d807100c60854366864d14722284721811f0139018e031897d128a020c04fc0371471020e0358a43000a074c03d406380e215b4002807b00c6047c04186cb10ae407c04f4083928a001403d8a290296020c80f86d3013f28e404ec06d1b79020e99a8dba80c701c44a2846b1c864ee499a8a29029636ec3aa80d300c501c64a2806b1486001403d81071bae48840388a39010608540e9897d21a2390c9dc82991452018c62c4083800a4f1c6eb406f876a0ee45c489f080d752bc9f089dd000a01ec4338037147201ac2b6806f00be028c0418159042a493c3b987f90e5e02744be918505460bf41bb8a11211228a430f8505097a375c6ef409da54228fc9038651044a3e1a041c005014601bc035856d0d920cfc71586d280df00dc51c800500f601b60f3896480d700dc51c8a0127c22774002807b00d604940ac805f042a079c92787730ff24f0451f861316f20652035c00500f626c40358a3f2702017c19f823280d726c450080371472001403d861300be05840ca4053820e014a002ca47297600146068a3e800b01bc51c806b042a089c2f685c125ba26c4374800507d20a8c0ba816d12d217ec3228eb2800b01bc51c806b25ba26c45238227042a0ac435180830d2e25f403681e5000a28448c78a4309421b7c7568a290ac628ca041c14900d6085452386971f2228a430c8a39013a020c2ba809f14223ab42508a4325ba170c2f889b10d4e1e24971409d82923e445148945016602746da8a11094201ac10a814b148e1ba436f834b146615e42928c8481673e44514806b042a25140a58a47143e3c7c89987e50f1e436c04ed2dd136101ae523806b24e244f2035c06f1472089c059897d03ca0ad452386e113ba05242a6806b01f60b7419989b10c2628fc04e81f11f0502ce0598a11140201bc51c83bd148e089c08286e113ba0a8c33086130c8a28fc96e8121136102ce36d856b295d01be5238037227901b6037806c813f291c05889dd295e072c04f40b185463dc204fc0970d2e433c93891bf042a0d943a54083948e38e40a494ba80e3020c099406f948e461489e406d9472089c4be81e5148e280452185c3295e01b44a280fb0dc227740a4808302860ed4909845d0ff6020439e8de3221101b652381df297501ae06d80a0807f00fc37280b300d600fc036806f0162049436e88ab11261b8c4898037013e079c0389145124204ac46440b1818200fc058806a816701ac0598c87013d02ce035809b007d027e04f803e816310dc04fc6dd1231025601b869326ca213c0c182bb0546444c330860d0bc901c694e91511ce101ae01f86dd11bd00fe04a80fd01da02cc07e8095111200fc44c80370c22235c43180e328724a8201fc86b01fe00fc04a86e111a900fe01b80d1012a045404f80b101ba1b8404a806d00e201ac46b80eb007d03760598691012a01b4038806b0a921f843da8ead0ad61b8446b90f9119d02c605980b101ba025437093a31199027e0368071013e203c3f1811b1d521524370803f816602c406e8095119e00fc468411b81a2025408ac6e111a5027e059807100de0454318809e822b025408a403f8ad600fa07fc0952775034607f809501a202cc05880dd1b99045637088da81ff1b8405980b101ba02546b9856301d902ce04a80b28163025405880b391ba1b8449240b1812a02c405940fd8dc221aa076d3bb11a902ce9dd80b281d73aa41de911a81a34eec48940b391aa1b8448940b18ade33546b9807100d601bc36686cb23d602c46d280b31b5902c691e91ea812b02540de80b081674ebc10640b1812a02c40008531029202cc03d80010a0a034206ed33523d503463488857107a3b7442c40b3812a02c4000852d10a502c604a80b30162247404a8e711022203c3c780dd01a2231c55688fc81c701ac0378c3c8163038c44f80950162229c44886c900d601bc947856b11fa03443b0825703ca02ca058c0e3113e03ac36480b110f20254036807100d61b4c42b856b12161cdc47e40eb80d601bc34b86950d26229c47e891501a21d8498a40e3816221e404a806b00de461447e80d10f1a037446388750472038c42b86970cd2368c4538167024604246df40e390f201b4038806b12163aa43f2873f02f63b5445340dd80da01bc992834d114e0ac496e88be81a302c443c809500da01c4035873d0fc605ec75488a726fa242a060c037012902ce01b8914816306f404a409f8c22218a04ac85d0dbe21aa045c08b0d7a23bc35e8131013e1b7404a86e30182351a04fc0950d7a02c404f8c9a81634d6412586bd03d23dfc3718c9b055a0abc11182a7137d026e96e8436812b145464e92dd01161af447786dd0a2a092c64e82a7024a1af49ac81e90e9a1b8c41689bf010e0abc6448f7f0c26351a045c173043e1af464d92dd0dc61b7458f8173043e022c6a58ff70ffa1ddc2e186bd024a263c690849705c626fc08493c70f6d022e37186dd163e079435e8c9b02e6087c092812b137e022c6a392a10ffa1ddc92792dd131d022e37186bd193604ac4df86dd163e07940b9821f024a481c30982250292263c37b914505c60ed40a5912b2865021e09286bf2726198c446406186f6)))) (q (q (ReplayFast.packedGroup 6 0x37d40178dd1179a38da017c0f30d2a1a5c62880a30da21a4c34886950d2e035c9c38e9d1c6e11cc130834300e61462016c6d10a0a16f434886950d2e00b46c780eb1ace11e42d7802f1ac603cc62890cd023e4e1c6c0840302e60f046af402f8d221a5464084c109ca36042098cb8805b00c401787bd245e102c0ca86d10a0a16f405186710d221a5433b80d703fa140c0168e7d296a00cc0718e2a805b028c330806b08160654072802d086900c6051840b0cc21a4434b8e8d1bfa035c751833f00d60b9472e81a11c7d00be2d784790d261a5424d84990806102c20284511f7d00b634b80dd005e00b4018841d1b7a03e46ce40eb9b16361c34a8d8f297a16bc50440e581ca03ac6b682131c4103ae10c8d7081cb028c6bb8e27041e391a071c2192671037e06e8d81007a35b206ec033006238c206dc6e50a31035e34b86930d22075c00240d3841e000a065c5191b79028e05181f90d261a5c00f8e0081471a4400281f90d221a5c051829f0196497471540cb83f21a4c34b80b4818b02d428c40c1806e390c44e91d707524802050c1d700e5023e08386e3009501f6028805e80c31b844e9404381962ae2015c0891906056a005c0370d2621dc02180a10c2e186408581490182002c03e80610c9215dc0c8802b065206e203ec00b0546198405086190216183402180370d2624147568577002a0a02005c00b011e0fa2005c69300161b4c05088770c32039406082a30cc2042c021803700c206440fa92fb05da507403e90f50e4e070c9578c15050102ae245866081433acc30b8619099a0a8c571860d012a0a140858043006e07d480581a3071a0d3c09491130bc902561428ca90625010e30c8ae30d961a4c8228f751d66183404a804307d21a2425b4095812a1a4c3658c871eea4ee430b9045006e047c050409581560cdc04a80048087031475381b50546010c2b08ca90c6e3e62021c0430362040c1c640c595c603141428eb2818b034c57182a30c1a198406b80c50b3e067c31b94ce81af034c06b859d152d035e1518037277207d406986190cc243d430b860d09622b8c43b842b120a1f4c081863719662fd2069c6190546198430692288157321c30b833e812b0254151869315c60b8c1f4800b0da6119c97d80ab2691034630e800c81972eac5c540b58dba02da059c6dd18b5021e3f886e50dba021c8e680b310ee02d40fa81b706f606fc06580c189163aca05acb2506660a8c00a824b0ada19840de811f1b5e06fc0db839703961dac3698d631ba237246e1804d01ae09a414b876500ba096c7918dd48167473401b8087024a1b74059851f0a4a003403980b7037a15b40b58799023e36bc31640b38dba021c8e680b5016600dc092833300e602dc71e8e3b219d02d601b84e5024a141405a833300e602dc64281bd039606fc3cc90d91c86320439c40b58a0a02ce1718849190a166c0df86611b420e72043c6e30dba28d436e80b5024a02cc36e86bf0d3e2d646068bdb010e079c58740b5828e46148fa40b3806e51aa01fc1251c59004e01f801280bb00fc02e40b1807e4a7a057c03f0dd9029e01f92148143049411f82e31bad02766508116805714ec00a853c801b02740128697075e006c1598021004e0eac006802b09720eb42e983ff018e02f471486b30292187c01b81c8801b02741d783ad0036009401080270566052434b8125221a003469884b90ba60ffc5318768801b0eac01082b30d2e0be471486cd115e35fc3b4881f001a48aa04ec09d25ca1a5c3be409da5ee0acc34b809d14ba0fe41fe802b018e17fc2fa9130813b383419a8149013a0fdc30f810d279102761fd909705661a5c88284f90bfe52a2028c0b100a2052430e809d064e0012028c09d064e0014058809d064602844eb831b0c2227644ef861d032a07c49f68125163a1ec405380510d8e149c6d840a793b2274457b88010fea1f1494788731fb627342b889ce80a30274191831b0c2227640f8861d01624fb40928b1d0f62065434086b10d820b7c4e880510376143472089d48143027419386170009027604e85110142049401b92e681430274288832f024a2674092809d0a2210dc4d5409d8c3a02c404e814903b1027e19680a0813b02cc05385ad013a027c03d409d816602bc092809d0dba2e62059c403015e0524092920c81634864050807a814f029c057c1251365029e36f80a6813b0cb404e40a7824a26a2050c09d013e0c7c09280ae813f1d9c18f81251352000418f81250636230c2968531134a268c4cf8617066226aa04ec31f0a21024e36f8a2a811b28ac29880838dbe288a040c52d000101c6362800080df2d242918001067501b60b7809308e20502035c2fb1149018e0f382752781015e58b812518660c7c5f14005a95e01ac0028057298e018c040806d12fa03ec0378dd7023e0bac05380bb017a028406f871700323f2c7d98243049a3f12037c037000a01ac02b94c700c615ac041806d01f602045008a43147214642e1845d1f125264037406d80d6015c03180811452531c4a293e113ba01c40364083889a009c012801b095a4cba038c56b0d2a39044509335042a052c3aa8e171cf611340138c8e80db027c50894c7000a015c500894500d6290c03d806d1745018e002807b006e28e403680371472158c002807b298e251402b8a0100d6) (q (ReplayFast.packedGroup 6 0x1dbc09285dd001e2e1c0958b4b00e602dc9278b3880e7026c3f8400f8fe210dc96e808b0fe210dc05a8125010e20b43a6875d0fea177405b8073132a003c8d385e717e60ed42399427240d02d63f88437010e20b43fa85dd253a4b7405a40e38d0a038a07dc69f12e1025e042819481230a8c130816d1a9a0a8c44081250d9600bc36486cd037a0e74649921d0122025c60092ff043503e6298800081e714a400040f189a25092076d0ab214a1504815405380a6496a00ec01d149d03ae00e883681cb007432b40e3803a13a206fc01d0615037600e84fe81b7007468d40d9803a180a06bc01d0609035600e90ce819f007486a40cb803a300a062c01d0b2d02c600e88a0814f007496c40a3803a38a2050c01d17fd027600e910681270074369408d803a1a3a044c3cf1b6a15c43098d6a810b1af4371909303124d6a031c567005d016602c803723990186528819480b301643f8405ba4fa016636e8437147500be02d808d005e0524515808500c60234017809d032a024c61780591a5e0584588402f803a01840008505011a05240178063032a149c29689a700f6281c50a82ad0d5a127c5c28a2725ea022204ec9f9011a01f40308001005e511c99d815080c7018430b80a1005e0184046805b013a00340ca944700c62f7c5e083b910e61fec3e580a3179644a41108bd481470234030802f00b60274717406380c6018402d874f0429018e5128061005e023402d809d288e04940ca806315ea0ee437b8aab07d206346b940638142049403140a1805e0184046805b013a511c030805b00b21d3c046800d024a06543088d3517c231745898ce903ce2de204ec10123fe443204ac3fd006a4dd2046c61d00c1020e006815680d70074920402f805e016a02ec3bb0329015e0f3805e806715ac04e93fc805f0184035802f1fea0654000852d0a0a1d3c092805d0c2e01ec5128215140e066449d402f806602340418095005e34dc9f88083151a340c0848c33055a015c5b981e905ae07dc3b983bb0ff206548d3814e80af020c5468c3300ba0a8c02b93eb0ee60ba433086671a7502560178033011a020c6198d37162e4fc48c294a11a7500ce01780830065023602e8083005e2f8a041c05d00f600040358527142a000403580830a0a023449d89a7055a185c2628a2503d2011a046c00100d614b450340898c2e2892041c08d000101ae0418a2a80bb018430e805c80c300bc002405d8292016e0308a2a805b00340ab91d7005a21ba02cc02f0c2e00ce01b93f0805f1b745154009856a0d74a7090f104b6097c1528185001202242aa402d843a204a00ec02f00ba00b4211805900d63204272805b00661a4434a86971bae07f43488697003901ae02d802d01461a4c34886971c76033c28c4059805a49cc051805904c2016c34986910d2e032a02ed33b0059016e016803301c200b436886930d221a5c0b68e67068611cc050405982da00b2026ca09127a263a019c0d7005a00cc21182f115d900ce74e8ea1005a02a420d8e97006310140ca402f81461982016c05d01461a4c3488697005a184c07d8b01005e35b2016c05d0806028c33093690c26105c209802d1d823a2c76880331c7600c407183470e023b24379826d012a39ca016c05d0826037c051936900b21be48e0804d00ba028c33086130d261a4434b802d012a00be12d80c4805b013401784e519020174209806b005a1b446de8ddb061a381447481ab0aae002423940599b520172026c02f09ca0174209806b00b6028c02e9369080601343de922f01be016202dc05d0146184c330802d091219d458082890c8203c448288b2809b028c9b480df01ca029c075804d00ba100c072805b0e021bcc37c91c3238237c47198e53061a06846e28ea5202238541728e6d1d560e3c8dc40a780ba100c05193691d7e3aec23b85b50935013602e840301464da4072805b0e061f0434986910d2e03ac3398e571c6e099c43f804d0496036a035c02d014606bc27e8661062e036202ec19500ba01ac0518661015252da035c05d032a028c3308d87080a02a46c0405d80ba029c6c5405d805a028c3498695091201ac0538e8b1d820f7ca588c9108a236cc02e81db1c75029e01680a309de03b2035c195080e00b405186610daa3b4202ec5ff01c9013606a86fc805b017402680dd1ace00b427a8d8a80bb013406e802d014619849b4805d01e601ac20380a9014d01ae06b80a30d221a5c0ca841708263a2c76c8ea11d8211e419f806b00660bdc72d8eb1033a09a410980b081e713d476840a789ea3b0202ec6710cee37d48c481950152101c6f7404d814603e49b4804d01ba00b436886930d221a5c33b80d700ba3a2c75085bd1da23b646fc90d3067e0bec23c8c771d62396c2ad819d04d20ae421382130116029a02ec0d7014603e49b4804d01e6100c06e86910d2a1a5c29b85ad01fa37a46f28df51bfa0d0c23c8397093637ac3dc826900b903f605186130cc24cdc0118c9901f7039402f40f981e600b420b8d8a81e7028c076c2810cc103ae0518e871aee0d1c74140dd824e028c33086930ce21a4433b802f23120e1a06cc48b1b0500be0518661005e017a018c0a310c900b605186610da219c434886950cee14142de802d024e140c1c0802f9a820392016c0a3005e00b49b480d91aed00be36885050b7a) (ReplayFast.packedGroup 6 0x2c463a818b013101160028a630d861b3415a80a30c2205240394041801601ac08e8045250500ce04490f0805b184400240298c3a0012013c0050ae615ac00081c480431dec045401d80e203b404f873480170014005806f0c3a0084291800b0d62009c254801d074600a4648401d8a4601a400580210d62009c8b58041022204645b084a910822d2416d80a3013a007468980aa8043009c25483ef07ea0fdc01093fd0d9e2d2416d809c8043148c00586b1004e0fdc1fa84a907de044408c802100d21364893838529123abc03a8079017e37ec2818087005a230a013c0330c22009a019c52308264322013c523204a432401086b1001603da010c5230c1e009c01090c90e620f741e680c319b90086013860f039a186c358852300d2002c2548119022202cc633808d056e15fc01089108053031c8ce8ba0804f148c034800b1c9100762d9801d0051002e00580158c2e0012005c00b001a14848d980048017009c254801500161b3c04b8571000a148c02482010d7215cc01980690c3a01ce1fd92e5201d012635c868b05762f4406c40278016001429185731692009c17993d509121844398861d06520fea013c0270016001429185730d9e1ae4254808d006618442ed403381420ca2013c00b000a148c2b984a90032009c221861d14c1002e002852300d2002c01988d90dc2246a019c033000a148c034800b192d00ce00280330d061a2c30e80c080670054002852327fa372c03f804900d212a401980cd0f3100ce35c8076801712a400293fd00fe002c2df86b90076170c047803300e6265203bc08d074633ea019c00b0cd601fc0838125000a005435c84a90b7e00ec16987730ff2170c9fe83b5006601ce042807700f202a432140338c4a179a005c00527fa0ed4291806900fe041c00a8125006601cc836800b154500ce002852300d200cc5d34085821e012400a8e2507da0f1ca274033800a148c019861d0eb100ce002852300fe00cc9fe8e1b00d601a46428cab1ae61664a44407fa8920012038c0b52159014e02989fc806f039c0a4808500fe00dc0de80b7010a03540a4807d098622d400f83df00e2014c829408581ce06f405b933b0109039e07c8004810b05242618be700021b1404240b78102001205ad0b30a8240b2059c6c926560102052c6e11481027e203819480ab01540ca409b8812065204cc53f0aed00be2ae802e812f15940174093896200ba03fc07f0009023e0248116811701441774089874e03c2034c4e500d1021e2d492850b4d021602888808027013c0094073813e0a4a036c0510bf5016e02880e680b310840a640538bba2c62025c051180d002e3708ab4800b002c002403b8d9a0aec046400b8d7a2ba4005400fa86e08141438ff08017016401d800b00a61b24052800f0dba3d5454a8e411a1e142c484403b801e016c1718053009600ec04985b3001e22d4043882d0f8a00ec364800f0d360354017934724d2450c118400b8126003c9e286dd0126012c372800b1761012e049806d0096003c9e2406d8126012c35e80372125012e95c8059009601b40f18093014a003c35e811f116a0b647d68777067e20cc043406d80b2003c4bb404b80b20b8c04486bd0096187a02cc0530b9605040498619032a00dc052808480971834007805b05c6014c02c82bb057a012c1bb92070ca249b4330405980b2012e306804a80b3014c17185d10d6e1b24868808c80a7014c045806d00b2022c3f8805300e64b7404c816e80e7024c0458059010e20b43b7807300a60294047853881273d5c02940918046005c012836c8117014c7ab805300e602940858619012d01ce01b8053801e51aa025c6bd1aaa003e00781250cb100ae7c7802e801f0b8c007865900e60b1c04581950122012c36682bb00a603540158b6d0109014e9e3804b8096159c3658092809702440398659010e20b43c287870ede20ac1728451001e00bc0258053013603ec25185c30b8a1b743728a99029644cc73b92590a8e160c0ce826f06e210c43d687928137026c36e8659001e0054510409b8cb2021c416876f00e6012c92781e70f8a022c0ca802f196e2dda025c04b020e19640398087105a409c0f386dd15bd012e32c8087105a01cc04887f5016a079c0598073016a079c04d8091257a2b6c2e1807303ce1964007801515ae127403982c70cb2021c416876f10561a7c37882cd0dc6434402540b58cb2021c41680910fea4a7436e8c6881670ed443d8ada81371964043882d0f8a022c0ca802f196e02ca048c0910116003c2ee86bd193a0ddc30f40918d92022c00785dd0d7a0fa404984652195022e007808b00e61964043882d0f0e1dbc02986dd0dca01ac067809118a5022e04480730cb2021c416808b204e079c95c408b858e121a039c659010e20b4404800f0d7a01cc82f82b30112026c04583c5016a02dca10939f23f502de1e29016816b170c17089072841022e0398659001e021c41687f5011620242e1887b076a241c04d92dd016a3e448ec40b58d7a388c64d408b80e603f49be807301fa15b435e8659013602d405b808b08d24c8496e93c881fb1af404d8d52816f044c19991fa816b16cc007409b80e61b2406a86590d7a0a6a045c41320bd01ce03986c901aa4d62039c659010e20c400789950cda4cfa007c6dd016a1fc421b8087105a))) (q (ReplayFast.packedGroup 6 0x1c00a801d0016004c99d935700ba3cfc00690b7042e000a005c02d001e002c05240038006010a011c00300c1007e00180a8803b000c1ef401b8006309a00cc0031a1d005e0018c5a801f00b4035800b8016003c00a8a3a801f1b8400a80790017002c00b807b001e017c9c680731cc6085437380c51469005e03d805f03ce000435183f2801f01ec02f93c100f6017c0f387fd0eee005a005c003003900162e0806c800700a4016800d004d0006000802b0052001400585ed0c8a077415d86c90006028c33080a707f50016014824b002201ec00a86e10dbe01e400280768017191c370807480031b840008029002a00dc004805f05ca001c005808500f2085402e802080031b840078647132a191400a806f05ca1a8c2f6807100022a140258019004a0114045877f100623d2007c2c705ca003a00cd2d524223af411c80b70d165382001c08f0005005e03e82d880270044020400f80a6000a006c0510007003c0928003013200c404a802d002e22041ff83fd162a004c06b800c8027003c0928003013200c404a802d002e220404483ff006a0372006c00f0112000c006803b0132031c05f80db061d000e0168002801b003c01880e309da1e5a001c0130062006404984e5001e049400f84f509d613bc0d380a10046000c05e803300ce2202001c00f024a0b94006803907f6006c1cf910d1e6a3bfc79e8ef1007a013c0cd80e9026a1c9405781cf03a2000c5808f248047003c092803f1e1e00cc0ff401f8032003c0488015002600c4049800b024a003420f84cf07be3bc47878023003e0a7445a40138062006404980ef00be0154017809f001a00c403d809309ca003c09284f509d613bc0d380a10066324401c83fb201a42ac7e9839f033603a482981e1002500d615d8033801e032405f80b4803300a400c402380ae01ea00cc04715c200c429a8033001e02241018019062a02d415d80bf07fd006600780310a6a006401180ad00fd006609f80c707fd005e007808900ce443405d80b90032005c101813f20b600d41874033801e049434286cf1102038402c402b8dc201a2007c02d0056013400780330dbe01ca019c02b009a1b9c007c00f00ee017c4d4807d009228ba007c05f1352003403d8a4104660a1c984800f000e00ca024c1f106ce0124001404d8062019400d80291e2e02f41fd4049850e4c24019402b805a01f40188049001a01340158daf00f61b84058402b801a00c4024804d023e00ac7e88099012a02cc1ff402b801a00c4024804d023e026404a805b00fa00aa02dcdaf29820d9c058807a809b00c404a933b018a017c0188095001a01f404088810132023407580e507fa031c2ff809d0006001c02d403180fa00a499d804d012e00c4017404d810e013201ac2bb010500c601a809b0062085c79a409ba152027c79d4043802200240208043000e42d2021c0110012020402190b901363d02021c0a900ba02aa000c001008502fe0008768808f000463f4005808e001205bc0010e0d02d60fd80048167000461440b1800224c2055c0010e1d001e0008006815300045fe40a78002344a050d3950009027600080a68133230c0024097a4fe001204ac5310009024e2948004811f1b0c002408d8d820012044c6b30009021e3578004810b00044e7408380020e22040c001070901fe00081c480f300044eb40778002275203ac00113b501ce00089de80e3000455c406f80022ea2035c00113b101a6000899c80a7000419d40518d8a0012026c6c70009012e0008b2a809314b4002404580022e72012c001004900be03e80050c3a00ba011c00500020afc01186b304060c546738c42805f0014022802f00923ce493f854480930014022802f2162026c853927f101501160028f65005f0004002802f038a4f24461802d07fd00be00286170092429c0228053005a15d48b591c7005e11b2024c005008a3a7c06789c4805f06040174045805a00140058a5d0a5a471c68490b280730ffc1fd800b275900be038802e806f020c0064027804e002c04a40258dc22eca00ec00101e9004606880048003001400086c5000a0044000801d09ca009401b8896804b0074272803900fa0044012811f005a00a4015c2091de200d47e9809f1fa90076008801d140a00140798044803b001430e800500be004400e8001009214d401b802b0c2e2862024c005008b017c01c8011004a000429380450f060132022c005000200e403e80250022047c2828163000a009401c8011023e01f4000802d04123bc46e386b1013e3f4c275873101923eb406f80d28057014402e81f2804b00140148025008a511a012c0050c2e004401483df0072014c03e8e9920a6007c06583e8803b00e403d4011800a0004008852f001600b44054011800a000400e92cb0d8a01240408010803b0014025802b0c22000436280490a5e0204005807d07b629741ff83fd018e0094a2f801c80970014000852f001618440a4812f009300142b980010a5e35cc362804580fa4cec440403980720012020c14900120e12006c0050c3a0014308800d0292298c0038149267600345318385163a012c02f403380a23ccc82882192131002600280090d8a298a004c2b5029200340d6800514c61b0c041800b0c2e1b3415a80a30c222e840198093096a3c2c0a4800d21e201040228009046a) (q (ReplayFast.packedGroup 2 0x2c0048011002a00b4002805f00f201ac10a8073000201a2002c00b001200440034003805a000c052805f0016002400880070dc2002c0098009267600443a5903b042a251c4d983630296018c947400180020012001c0a50006005402f800b0012004400f86e10032006c00b80230041000e00580090022) (ReplayFast.packedGroup 0 0x290006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36805 : (runProg 6 (evenMask 217) (s36805,get4 s36805 0) p36805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h82 h84 h94 h99 h104 h116 h118 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,Z7223,(R u1 Z4 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4857 u12 12) u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5425,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6230,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z268,(R Z4124 u84 84),Z7594,Z268⟩,⟨(R u71 Z1167 71),(R Z5011 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z5611,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6500,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5151 u84 84),Z1378,Z1378⟩,⟨(R u99 Z2235 99),(R Z5760 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3357,Z6766,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4784 u12 12) u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1591,(R Z5302 u127 127),Z1591,Z1591⟩,⟨Z2411,Z5998,Z2411,Z2411⟩,⟨Z3579,Z6929,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7322,(R u65 Z30 65)⟩,⟨(R Z994 u52 52),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u116 Z1860 116),Z5457,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2719,(R Z6350 u82 82),Z2719,Z2719⟩⟩,⟨⟨Z298,Z4248,Z7735,Z298⟩,⟨Z1222,(R Z5059 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z5642 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6554,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4719 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1398,(R (R Z5182 u84 84) u127 127),Z1398,Z1398⟩,⟨Z2270,Z5800,Z2270,Z2270⟩,⟨Z3420,Z6814,Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4802 u12 12) u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1666 1),Z5341,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),Z6052,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3633,(R Z6996 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7506 u82 82),(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1070,Z1070⟩,⟨Z1905,(R Z5502 u127 127),Z1905,Z1905⟩,⟨(R Z2770 u118 118),(R Z6392 u82 82),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4364,Z7814,(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z5083 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5674,Z2151,Z2151⟩,⟨(R u116 Z3105 116),Z6614,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4746 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5223,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,Z5841,Z2310,Z2310⟩,⟨Z3491,(R Z6851 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4820 u12 12) u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1735,Z5365,Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7103,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4028 u12 12) u76 76),(R Z7543 u82 82),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z4951 u127 127),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z1955,(R Z5565 u127 127),Z1955,Z1955⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6448,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4472,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5119 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2187,(R Z5716 u127 127),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6713,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z635,(R (R (R Z4763 u12 12) u76 76) u84 84),Z635,Z635⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨Z2347,Z5956,Z2347,Z2347⟩,⟨Z3533,Z6897,Z3533,Z3533⟩⟩,⟨⟨Z866,(R (R Z4838 u12 12) u76 76),Z866,Z866⟩,⟨Z1760,Z5392,Z1760,Z1760⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6184,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3738,(R Z7147 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7235,(R u1 Z12 1)⟩,⟨(R Z969 u67 67),(R (R Z4861 u12 12) u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1833,Z5433,Z1833,Z1833⟩,⟨(R u99 Z2658 99),Z6244,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z286,(R Z4139 u84 84),(R Z7607 u104 104),Z286⟩,⟨(R u71 Z1174 71),(R Z5020 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5617,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2961 121),(R Z6516 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨Z1385,(R Z5158 u84 84),Z1385,Z1385⟩,⟨Z2244,Z5772,Z2244,Z2244⟩,⟨Z3375,(R Z6793 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4789 u12 12) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1603 u127 127),(R Z5312 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2417,(R Z6012 u104 104),Z2417,Z2417⟩,⟨Z3593,(R Z6953 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3854,Z7334,(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R (R Z4881 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1879,Z5474,Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6360 u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4308,Z7744,(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R Z5063 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5649 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z6572,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z505,(R (R (R Z4733 u12 12) u76 76) u84 84),Z505,Z505⟩,⟨Z1405,Z5194,Z1405,Z1405⟩,⟨Z2276,(R Z5810 u127 127),Z2276,Z2276⟩,⟨Z3427,(R Z6824 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4806 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5346,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),Z6062,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3658,(R Z7082 u82 82),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3992 u12 12) u76 76),(R Z7513 u82 82),(R u65 Z70 65)⟩,⟨Z1075,(R Z4904 u84 84),Z1075,Z1075⟩,⟨Z1920,Z5511,Z1920,Z1920⟩,⟨Z2839,Z6408,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z332 71),(R Z4419 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1290,(R Z5089 u84 84),Z1290,Z1290⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5679 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6658,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z606,(R (R (R Z4751 u12 12) u76 76) u84 84),Z606,Z606⟩,⟨(R (R Z1469 u30 30) u61 61),Z5231,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5848,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1743,Z5373,Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6134,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7119,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4045 u12 12) u76 76) u127 127),(R Z7561 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z4957,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5583 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),Z6460,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4492,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R (R Z5126 u84 84) u127 127),Z1347,Z1347⟩,⟨(R Z2210 u35 35),Z5727,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3317,Z6727,Z3317,Z3317⟩⟩,⟨⟨Z646,(R (R Z4768 u12 12) u76 76),Z646,Z646⟩,⟨Z1564,(R Z5276 u127 127),Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z5964,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,(R Z6903 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z882,(R (R Z4842 u12 12) u76 76),Z882,Z882⟩,⟨Z1764,Z5401,Z1764,Z1764⟩,⟨(R u116 Z2589 116),Z6194,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3754,(R Z7158 u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,Z7253,(R u1 Z17 1)⟩,⟨Z975,(R (R Z4866 u12 12) u76 76),Z975,Z975⟩,⟨(R u99 Z1846 99),Z5439,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6256,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z290,(R Z4183 u84 84),Z7639,Z290⟩,⟨Z1193,(R Z5041 u127 127),Z1193,Z1193⟩,⟨Z2041,Z5628,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6532,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z476,Z4660,Z476,Z476⟩,⟨Z1389,(R Z5165 u84 84),Z1389,Z1389⟩,⟨Z2250,(R Z5782 u127 127),Z2250,Z2250⟩,⟨Z3384,(R Z6798 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z705,(R (R Z4793 u12 12) u76 76),Z705,Z705⟩,⟨Z1611,Z5318,Z1611,Z1611⟩,⟨Z2427,Z6020,Z2427,Z2427⟩,⟨Z3606,Z6972,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R Z7489 u82 82),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z4885 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1894,Z5484,Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z6370 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4328,(R Z7759 u104 104),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5069 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z5656,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),Z6586,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4738 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1419 u12 12),Z5199,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨Z3443,Z6836,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4811 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5351 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2460 64),(R Z6084 u104 104),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3670,(R Z7087 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4009 u12 12) u76 76),(R Z7522 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z4922,Z1082,Z1082⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,⟨(R u120 Z2852 120),Z6418,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4435,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5100 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,Z5689,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z6674 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,(R (R (R Z4755 u12 12) u76 76) u84 84),Z621,Z621⟩,⟨Z1485,Z5241,Z1485,Z1485⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨Z3512,Z6888,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4829 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z5380,Z1750,Z1750⟩,⟨(R u121 Z2544 121),(R Z6150 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3718,Z7128,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4064,Z7569,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4965 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),(R Z5597 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),(R Z6476 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4532,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1369,(R Z5132 u84 84),Z1369,Z1369⟩,⟨Z2222,Z5741,Z2222,Z2222⟩,⟨Z3323,Z6738,Z3323,Z3323⟩⟩,⟨⟨Z651,(R (R Z4775 u12 12) u76 76),Z651,Z651⟩,⟨Z1578,Z5287,Z1578,Z1578⟩,⟨(R u126 Z2391 126),Z5978,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R Z6912 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z926,(R (R Z4847 u12 12) u76 76),Z926,Z926⟩,⟨(R u99 Z1802 99),Z5408,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2635 u52 52),Z6210,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,(R Z7174 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7268,(R u65 Z22 65)⟩,⟨Z982,(R (R Z4870 u12 12) u76 76),Z982,Z982⟩,⟨(R u99 Z1853 99),Z5445,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6276 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z294,Z4203,Z7688,Z294⟩,⟨(R Z1207 u56 56),(R Z5053 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2054 u56 56),Z5634,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3018,Z6540,Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4691 u127 127),Z486,Z486⟩,⟨Z1393,(R (R Z5171 u84 84) u127 127),Z1393,Z1393⟩,⟨Z2259,Z5790,Z2259,Z2259⟩,⟨Z3390,Z6807,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),Z5325,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2432,Z6036,Z2432,Z2432⟩,⟨Z3611,(R Z6987 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7497 u82 82),(R u1 Z42 1)⟩,⟨Z1058,(R (R Z4892 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1899,Z5489,Z1899,Z1899⟩,⟨Z2764,(R (R Z6384 u82 82) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4344,(R Z7787 u104 104),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),(R Z5075 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5665,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z6600,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R (R Z4742 u12 12) u76 76),Z535,Z535⟩,⟨Z1433,(R Z5207 u127 127),Z1433,Z1433⟩,⟨(R Z2292 u76 76),(R Z5827 u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3454,(R Z6843 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4816 u12 12) u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1724,Z5355,Z1724,Z1724⟩,⟨(R u80 Z2487 80),Z6104,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3689,(R Z7094 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4019 u12 12) u76 76),(R Z7535 u82 82),(R Z163 u12 12)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1937,(R Z5541 u127 127),Z1937,Z1937⟩,⟨(R u120 Z2858 120),(R Z6432 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4448,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5107 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2180,(R Z5701 u127 127),Z2180,Z2180⟩,⟨(R u64 Z3221 64),Z6690,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z628,(R (R (R Z4759 u12 12) u76 76) u84 84),Z628,Z628⟩,⟨(R Z1496 u94 94),Z5247,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2342,(R Z5865 u127 127),Z2342,Z2342⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4833 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5385,Z1756,Z1756⟩,⟨(R u121 Z2551 121),Z6172,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3732,Z7134,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,Z7589,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z4986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),(R Z5607 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z6490,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5146 u84 84),Z1374,Z1374⟩,⟨(R u99 Z2230 99),(R Z5752 u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3351,Z6745,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4779 u12 12) u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1582,Z5294,Z1582,Z1582⟩,⟨Z2401,Z5988,Z2401,Z2401⟩,⟨Z3572,Z6921,Z3572,Z3572⟩⟩,⟨⟨Z941,(R (R Z4851 u12 12) u76 76),Z941,Z941⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5417 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6218,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3780,(R Z7204 u82 82),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7227,(R u1 Z5 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4858 u12 12) u76 76) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨Z2652,Z6232,Z2652,Z2652⟩⟩,⟨⟨Z269,(R Z4128 u84 84),Z7596,Z269⟩,⟨(R u71 Z1169 71),Z5012,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5613,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2958 121),Z6510,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4620 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5155 u84 84),Z1379,Z1379⟩,⟨Z2238,Z5766,Z2238,Z2238⟩,⟨Z3359,Z6767,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4786 u12 12) u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1600,Z5303,Z1600,Z1600⟩,⟨Z2412,Z6000,Z2412,Z2412⟩,⟨Z3581,(R Z6946 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,Z7328,(R u65 Z31 65)⟩,⟨(R Z996 u52 52),(R (R Z4876 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 Z1864 116),Z5462,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2731,(R Z6352 u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z302 7),(R Z4252 u127 127),Z7737,(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),(R Z5060 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2095 57),Z5645,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z6558,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z491,(R Z4720 u127 127),Z491,Z491⟩,⟨Z1399,(R Z5188 u84 84),Z1399,Z1399⟩,⟨Z2271,(R Z5801 u127 127),Z2271,Z2271⟩,⟨Z3422,Z6818,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4803 u12 12) u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5342,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2449,Z6054,Z2449,Z2449⟩,⟨Z3635,Z7001,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7508 u82 82),(R u65 Z65 65)⟩,⟨Z1072,(R (R Z4899 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1911,Z5504,Z1911,Z1911⟩,⟨Z2771,(R Z6400 u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z326 71),(R Z4368 u127 127),(R Z7843 u104 104),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5086 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5675,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z6618,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4747 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5224,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5842 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z6852,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4821 u12 12) u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1738,Z5366,Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z6126,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z7104,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4031 u12 12) u76 76),(R Z7554 u82 82),(R (R Z190 u67 67) u84 84)⟩,⟨Z1129,Z4953,Z1129,Z1129⟩,⟨Z1957,(R Z5571 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6452,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4476,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5120 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2188,Z5718,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6717 u82 82),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z637,(R (R (R Z4764 u12 12) u76 76) u84 84),Z637,Z637⟩,⟨Z1554,Z5266,Z1554,Z1554⟩,⟨(R u126 Z2377 126),Z5958,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,Z6898,Z3534,Z3534⟩⟩,⟨⟨Z875,(R (R Z4839 u12 12) u76 76),Z875,Z875⟩,⟨Z1761,Z5395,Z1761,Z1761⟩,⟨(R (R Z2584 u52 52) u58 58),Z6188,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3739,Z7148,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R Z7243 u104 104),(R u1 Z13 1)⟩,⟨Z971,(R (R Z4862 u12 12) u76 76),Z971,Z971⟩,⟨Z1836,Z5435,Z1836,Z1836⟩,⟨(R u99 Z2659 99),Z6248,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z287,(R Z4152 u84 84),Z7608,Z287⟩,⟨(R u71 Z1175 71),Z5021,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5621,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2962 121),Z6518,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4643,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,(R Z5160 u84 84),Z1386,Z1386⟩,⟨Z2245,(R Z5773 u127 127),Z2245,Z2245⟩,⟨Z3376,(R Z6794 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4790 u12 12) u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1604 u127 127),Z5314,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2423,Z6014,Z2423,Z2423⟩,⟨Z3594,(R Z6955 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z7354,Z35⟩,⟨Z1046,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1046,Z1046⟩,⟨Z1885,Z5476,Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6362 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4311 u127 127),Z7745,(R u7 Z306 7)⟩,⟨Z1235,(R Z5065 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z5652 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z6578,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,(R (R Z4734 u12 12) u76 76),Z512,Z512⟩,⟨Z1407,Z5195,Z1407,Z1407⟩,⟨Z2279,(R Z5813 u127 127),Z2279,Z2279⟩,⟨Z3428,Z6826,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4807 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5347,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2453 u127 127),Z6068,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3661,(R Z7084 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z3996 u12 12) u76 76),(R Z7514 u82 82),(R Z87 u82 82)⟩,⟨Z1076,(R Z4906 u84 84),Z1076,Z1076⟩,⟨Z1921,Z5513,Z1921,Z1921⟩,⟨(R Z2848 u56 56),Z6410,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4420 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1291,(R Z5091 u84 84),Z1291,Z1291⟩,⟨Z2164,Z5680,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6660,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,(R (R (R Z4752 u12 12) u76 76) u84 84),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5234 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2323,(R Z5849 u127 127),Z2323,Z2323⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4826 u12 12) u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1744,Z5374,Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6136,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3713,Z7122,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7563 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),(R Z5586 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2946 57),Z6464,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4516,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R Z5127 u84 84),Z1349,Z1349⟩,⟨(R u99 Z2217 99),(R Z5731 u127 127),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3318,(R Z6734 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z647,(R (R Z4772 u12 12) u76 76),Z647,Z647⟩,⟨Z1566,Z5278,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z5968,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z6905,Z3550,Z3550⟩⟩,⟨⟨Z884,(R (R Z4843 u12 12) u76 76),Z884,Z884⟩,⟨(R u99 Z1793 99),(R Z5402 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2611 u82 82) u118 118),Z6198,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3755,Z7159,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,Z7259,(R u1 Z18 1)⟩,⟨Z976,(R (R (R Z4867 u12 12) u76 76) u127 127),Z976,Z976⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5441,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6260,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z291,(R (R Z4187 u84 84) u127 127),Z7643,Z291⟩,⟨Z1203,Z5045,Z1203,Z1203⟩,⟨Z2048,Z5630,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6534,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z483,(R Z4671 u127 127),Z483,Z483⟩,⟨Z1390,(R Z5167 u84 84),Z1390,Z1390⟩,⟨Z2253,Z5784,Z2253,Z2253⟩,⟨Z3385,(R Z6802 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4794 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1615 64),Z5320,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2428,Z6028,Z2428,Z2428⟩,⟨Z3608,Z6973,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7490 u82 82),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z4887 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1895,Z5486,Z1895,Z1895⟩,⟨Z2757,(R Z6378 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),Z4332,(R Z7760 u104 104),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),(R Z5071 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z5659,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6588,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4739 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1421,Z5200,Z1421,Z1421⟩,⟨Z2289,(R Z5822 u127 127),Z2289,Z2289⟩,⟨Z3445,Z6839,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1704 65),Z5352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2462 64),Z6086,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3674,(R Z7089 u82 82),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4011 u12 12) u76 76),(R Z7523 u82 82),Z141⟩,⟨Z1088,Z4923,Z1088,Z1088⟩,⟨Z1925,(R Z5520 u127 127),Z1925,Z1925⟩,⟨(R u120 Z2854 120),Z6426,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5101 u84 84) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2173,Z5691,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6680 u104 104),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z623,(R (R (R Z4756 u12 12) u76 76) u84 84),Z623,Z623⟩,⟨Z1487,Z5243,Z1487,Z1487⟩,⟨Z2332,(R Z5859 u127 127),Z2332,Z2332⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4830 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R Z5381 u127 127),Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R Z6152 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,Z7129,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4088,Z7578,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4978 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5599,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2950 121),Z6478,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5138 u84 84),Z1370,Z1370⟩,⟨(R u99 Z2223 99),(R Z5746 u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4776 u12 12) u76 76),Z652,Z652⟩,⟨Z1579,Z5290,Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z5980,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,(R Z6918 u82 82),Z3568,Z3568⟩⟩,⟨⟨Z935,(R (R (R Z4848 u12 12) u76 76) u127 127),Z935,Z935⟩,⟨(R u99 Z1803 99),(R Z5411 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6212,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3775,Z7175,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7308 u82 82),(R u65 Z23 65)⟩,⟨Z984,(R (R Z4871 u12 12) u76 76),Z984,Z984⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5447,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2706 116),Z6278,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z295,Z4216,Z7693,Z295⟩,⟨Z1210,(R Z5056 u127 127),Z1210,Z1210⟩,⟨(R Z2055 u56 56),Z5636,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z6548,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4692 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1394,(R Z5172 u84 84),Z1394,Z1394⟩,⟨(R Z2264 u12 12),Z5794,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3412,Z6808,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4799 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1649 80),(R Z5326 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2434,Z6040,Z2434,Z2434⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7501 u82 82),(R u1 Z44 1)⟩,⟨Z1060,(R (R (R Z4893 u12 12) u76 76) u127 127),Z1060,Z1060⟩,⟨Z1900,Z5492,Z1900,Z1900⟩,⟨(R Z2766 u118 118),(R Z6386 u82 82),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4348,Z7791,(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R Z5079 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨(R Z3069 u127 127),Z6606,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z538,(R (R Z4743 u12 12) u76 76),Z538,Z538⟩,⟨(R (R Z1441 u76 76) u84 84),Z5209,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2293 u76 76),Z5833,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3455,Z6844,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4817 u12 12) u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1726,Z5356,Z1726,Z1726⟩,⟨(R u80 Z2493 80),Z6108,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3690,Z7096,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4020 u12 12) u76 76),(R Z7540 u82 82),Z164⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z4936 u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5550 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2864,Z6434,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z361 71),Z4455,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1317,(R Z5111 u84 84),Z1317,Z1317⟩,⟨Z2183,(R Z5704 u127 127),Z2183,Z2183⟩,⟨Z3231,Z6692,Z3231,Z3231⟩⟩,⟨⟨Z629,(R (R (R Z4760 u12 12) u76 76) u84 84),Z629,Z629⟩,⟨(R Z1497 u94 94),Z5249,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2344,(R Z5868 u127 127),Z2344,Z2344⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4834 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R Z5389 u127 127),Z1757,Z1757⟩,⟨Z2556,(R Z6178 u82 82),Z2556,Z2556⟩,⟨Z3733,Z7136,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,Z4116,Z7591,Z247⟩,⟨(R u71 Z1161 71),Z4989,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z5608,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6492,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4568,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5147 u84 84) u127 127),Z1375,Z1375⟩,⟨(R u99 Z2232 99),Z5754,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4780 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨Z2402,Z5990,Z2402,Z2402⟩,⟨Z3574,Z6922,Z3574,Z3574⟩⟩,⟨⟨Z942,(R (R Z4852 u12 12) u76 76),Z942,Z942⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5418,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 Z2646 116),Z6220,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3782,(R Z7207 u82 82),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,Z7229,(R u1 Z6 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4859 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1829,(R Z5430 u127 127),Z1829,Z1829⟩,⟨(R u99 Z2655 99),(R Z6238 u82 82),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z270,(R Z4131 u84 84),Z7599,Z270⟩,⟨(R u71 Z1171 71),Z5013,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5615,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,Z4624,Z436,Z436⟩,⟨Z1381,(R (R Z5156 u84 84) u127 127),Z1381,Z1381⟩,⟨Z2242,(R Z5767 u127 127),Z2242,Z2242⟩,⟨Z3372,Z6769,Z3372,Z3372⟩⟩,⟨⟨Z683,(R (R Z4787 u12 12) u76 76),Z683,Z683⟩,⟨(R Z1601 u127 127),Z5308,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2413,Z6008,Z2413,Z2413⟩,⟨Z3589,(R Z6947 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7329,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4877 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1871,(R Z5463 u127 127),Z1871,Z1871⟩,⟨Z2735,(R Z6356 u82 82),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z303 7),Z4292,Z7742,(R u7 Z303 7)⟩,⟨(R u120 Z1224 120),(R Z5061 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),(R Z5646 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3030 57),Z6566,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4731 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1401,(R (R Z5189 u84 84) u127 127),Z1401,Z1401⟩,⟨Z2273,Z5802,Z2273,Z2273⟩,⟨Z3424,Z6819,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4804 u12 12) u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),Z5344,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6056,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3641,(R Z7011 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3984 u12 12) u76 76),(R Z7511 u82 82),(R u65 Z66 65)⟩,⟨Z1073,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1073,Z1073⟩,⟨Z1914,(R Z5505 u127 127),Z1914,Z1914⟩,⟨Z2825,Z6404,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4392,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1282,(R (R Z5087 u84 84) u127 127),Z1282,Z1282⟩,⟨(R (R Z2159 u46 46) u58 58),Z5676,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z6628,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4749 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z5845,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,Z6859,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4822 u12 12) u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1739,Z5371,Z1739,Z1739⟩,⟨(R u57 Z2515 57),Z6130,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,Z7112,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4036 u12 12) u76 76),(R (R Z7557 u82 82) u104 104),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z4954,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨(R u57 Z2940 57),Z6454,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4480,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,(R Z5121 u84 84),Z1341,Z1341⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6719,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z641,(R (R (R Z4766 u12 12) u76 76) u84 84),Z641,Z641⟩,⟨Z1557,Z5270,Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z5960,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z6900,Z3545,Z3545⟩⟩,⟨⟨Z877,(R (R Z4840 u12 12) u76 76),Z877,Z877⟩,⟨Z1762,(R Z5396 u127 127),Z1762,Z1762⟩,⟨(R (R Z2585 u54 54) u58 58),Z6190,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3741,Z7149,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z7249,(R u1 Z15 1)⟩,⟨Z972,(R (R Z4863 u12 12) u76 76),Z972,Z972⟩,⟨(R (R Z1839 u35 35) u52 52),Z5436,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6252,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z288,(R Z4160 u84 84),(R Z7623 u104 104),Z288⟩,⟨Z1182,Z5034,Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5623,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6522,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,Z4644,Z472,Z472⟩,⟨Z1387,(R Z5163 u84 84),Z1387,Z1387⟩,⟨Z2247,Z5777,Z2247,Z2247⟩,⟨Z3380,(R Z6795 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4791 u12 12) u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1605 u127 127),Z5315,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2425,Z6016,Z2425,Z2425⟩,⟨Z3595,Z6961,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7357 u104 104),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z4883 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1888,(R Z5480 u127 127),Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6364 u82 82),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4313,(R Z7754 u104 104),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R Z5066 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z5653,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z6580,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4736 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1409,Z5196,Z1409,Z1409⟩,⟨Z2280,(R Z5816 u127 127),Z2280,Z2280⟩,⟨Z3430,Z6829,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4808 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5348,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3663,(R Z7085 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4004 u12 12) u76 76),(R Z7518 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z4919 u84 84),Z1077,Z1077⟩,⟨Z1922,Z5515,Z1922,Z1922⟩,⟨(R Z2849 u56 56),Z6412,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z334,Z4427,Z334,Z334⟩,⟨Z1296,(R Z5095 u84 84),Z1296,Z1296⟩,⟨Z2166,Z5683,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6664,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z615,(R (R (R Z4753 u12 12) u76 76) u84 84),Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),Z5237,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2325,(R Z5852 u127 127),Z2325,Z2325⟩,⟨Z3506,Z6885,Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R Z4827 u12 12) u76 76),Z811,Z811⟩,⟨Z1746,Z5375,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6138,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7124,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4048 u12 12) u76 76) u127 127),Z7567,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z4961,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5589,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),Z6470,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4520,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5128 u84 84),Z1358,Z1358⟩,⟨Z2219,Z5736,Z2219,Z2219⟩,⟨Z3319,Z6735,Z3319,Z3319⟩⟩,⟨⟨Z649,(R (R Z4773 u12 12) u76 76),Z649,Z649⟩,⟨Z1574,(R Z5284 u127 127),Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R Z5974 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,Z6906,Z3563,Z3563⟩⟩,⟨⟨Z889,(R (R Z4844 u12 12) u76 76),Z889,Z889⟩,⟨(R u99 Z1796 99),Z5406,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2613,Z6200,Z2613,Z2613⟩,⟨Z3756,(R Z7163 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7261,(R u65 Z20 65)⟩,⟨Z978,(R (R Z4868 u12 12) u76 76),Z978,Z978⟩,⟨(R u99 Z1848 99),(R Z5442 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2700 116),Z6270,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z292,(R (R Z4188 u84 84) u127 127),Z7648,Z292⟩,⟨(R Z1205 u56 56),(R Z5046 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2052,(R Z5631 u127 127),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6536,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,Z4687,Z484,Z484⟩,⟨Z1391,(R Z5168 u84 84),Z1391,Z1391⟩,⟨Z2254,(R Z5785 u127 127),Z2254,Z2254⟩,⟨Z3386,(R Z6803 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4795 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z5321,Z1637,Z1637⟩,⟨Z2429,Z6030,Z2429,Z2429⟩,⟨Z3609,Z6978,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7491 u82 82),(R u1 Z40 1)⟩,⟨Z1054,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1054,Z1054⟩,⟨Z1897,(R Z5487 u127 127),Z1897,Z1897⟩,⟨Z2758,(R Z6380 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),Z4336,(R Z7771 u104 104),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),(R (R Z5072 u84 84) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5661,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6592,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,(R (R Z4740 u12 12) u76 76),Z519,Z519⟩,⟨Z1424,Z5201,Z1424,Z1424⟩,⟨(R Z2290 u76 76),Z5823,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3446,Z6840,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4813 u12 12) u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,Z5353,Z1712,Z1712⟩,⟨(R u64 Z2471 64),Z6092,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3675,(R Z7091 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4012 u12 12) u76 76),(R Z7527 u82 82),Z157⟩,⟨(R (R Z1098 u30 30) u54 54),Z4926,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1928,Z5523,Z1928,Z1928⟩,⟨(R u120 Z2855 120),Z6428,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4443,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u58 58),(R Z5102 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2175,(R Z5692 u127 127),Z2175,Z2175⟩,⟨(R u64 Z3219 64),(R Z6686 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z625,(R (R (R Z4757 u12 12) u76 76) u84 84),Z625,Z625⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨Z2334,(R Z5862 u127 127),Z2334,Z2334⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4831 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z5382,Z1753,Z1753⟩,⟨(R u121 Z2548 121),Z6158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3727,(R Z7132 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4100,Z7584,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z4984,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5600,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6480,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4552 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5140 u84 84),Z1372,Z1372⟩,⟨(R u99 Z2224 99),Z5748,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3328,Z6740,Z3328,Z3328⟩⟩,⟨⟨Z657,(R (R Z4777 u12 12) u76 76),Z657,Z657⟩,⟨Z1580,(R Z5291 u127 127),Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z5984,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3569,Z6919,Z3569,Z3569⟩⟩,⟨⟨Z938,(R (R Z4849 u12 12) u76 76),Z938,Z938⟩,⟨(R u99 Z1805 99),Z5413,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z6214 u104 104),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3776,Z7176,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7309 u82 82),(R u65 Z28 65)⟩,⟨Z987,(R (R Z4872 u12 12) u76 76),Z987,Z987⟩,⟨(R u116 Z1858 116),(R Z5453 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6284,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z296,Z4220,Z7701,Z296⟩,⟨(R u120 Z1212 120),(R Z5057 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,(R Z5637 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6550 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4715,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1395,(R Z5176 u84 84),Z1395,Z1395⟩,⟨(R Z2268 u12 12),(R Z5795 u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3413,Z6810,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4800 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5327,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2438,(R Z6046 u82 82),Z2438,Z2438⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3975 u12 12) u76 76),(R Z7503 u82 82),(R u1 Z45 1)⟩,⟨Z1064,(R (R Z4894 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1902,(R Z5493 u127 127),Z1902,Z1902⟩,⟨(R Z2767 u118 118),(R Z6388 u82 82),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4356,(R Z7808 u104 104),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5080 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,(R Z5671 u127 127),Z2138,Z2138⟩,⟨Z3071,Z6608,Z3071,Z3071⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4744 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1442 u84 84),Z5215,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2294 u76 76),(R Z5834 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3456,Z6845,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4818 u12 12) u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1729,Z5361,Z1729,Z1729⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6114 u82 82),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3691,Z7097,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4023 u12 12) u76 76),(R (R Z7541 u82 82) u104 104),(R Z166 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4941,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5561,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),Z6438,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4463,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5113 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2185,(R Z5707 u127 127),Z2185,Z2185⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6700,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z631,(R (R (R Z4761 u12 12) u76 76) u84 84),Z631,Z631⟩,⟨(R Z1498 u94 94),Z5256,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2345,(R Z5871 u127 127),Z2345,Z2345⟩,⟨Z3528,Z6895,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4836 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5390,Z1758,Z1758⟩,⟨Z2560,(R Z6180 u82 82),Z2560,Z2560⟩,⟨Z3735,Z7137,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z259,(R Z4120 u127 127),(R Z7592 u104 104),Z259⟩,⟨(R u71 Z1163 71),(R Z4990 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5609,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6494,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5148 u84 84),Z1376,Z1376⟩,⟨(R u99 Z2233 99),Z5756,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3353,Z6752,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4782 u12 12) u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1585,(R Z5297 u127 127),Z1585,Z1585⟩,⟨Z2404,Z5992,Z2404,Z2404⟩,⟨Z3575,Z6923,Z3575,Z3575⟩⟩,⟨⟨Z943,(R (R Z4853 u12 12) u76 76),Z943,Z943⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5421,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6222,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3783,Z7217,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R Z7233 u104 104),(R u1 Z7 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4860 u12 12) u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1831,Z5432,Z1831,Z1831⟩,⟨(R u99 Z2656 99),(R Z6240 u82 82),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z285,(R Z4132 u84 84),Z7601,Z285⟩,⟨(R u71 Z1172 71),Z5014,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z5616 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6514 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨Z1384,(R Z5157 u84 84),Z1384,Z1384⟩,⟨Z2243,Z5768,Z2243,Z2243⟩,⟨Z3373,Z6770,Z3373,Z3373⟩⟩,⟨⟨Z685,(R (R Z4788 u12 12) u76 76),Z685,Z685⟩,⟨(R Z1602 u127 127),(R Z5309 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2415,(R Z6010 u104 104),Z2415,Z2415⟩,⟨Z3591,(R Z6950 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,Z7332,(R u65 Z33 65)⟩,⟨Z1032,(R (R Z4879 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1876,(R Z5472 u127 127),Z1876,Z1876⟩,⟨Z2738,(R Z6358 u82 82),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z304 7),Z4307,(R Z7743 u104 104),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R Z5062 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2102 57),Z5648,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3031 57),Z6568,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,(R Z4732 u127 127),Z493,Z493⟩,⟨Z1403,(R (R Z5192 u84 84) u127 127),Z1403,Z1403⟩,⟨Z2274,(R Z5806 u127 127),Z2274,Z2274⟩,⟨Z3425,Z6820,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4805 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5345,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6060,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3656,(R Z7039 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u12 12) u76 76),(R Z7512 u82 82),(R u65 Z68 65)⟩,⟨Z1074,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1074,Z1074⟩,⟨Z1919,(R Z5508 u127 127),Z1919,Z1919⟩,⟨Z2836,Z6406,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z4415,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,(R Z5088 u84 84),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z5678,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z6656 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4750 u12 12) u76 76) u127 127),Z599,Z599⟩,⟨Z1461,Z5229,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5846 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z6874 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4824 u12 12) u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1740,(R Z5372 u127 127),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6132,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,Z7114,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4044 u12 12) u76 76),(R (R Z7558 u82 82) u104 104),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z4955,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,(R Z5576 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z6456,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4488,Z387,Z387⟩,⟨Z1346,(R Z5125 u84 84),Z1346,Z1346⟩,⟨Z2196,(R Z5724 u127 127),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6720,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z644,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z644,Z644⟩,⟨Z1560,Z5271,Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z5962,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z6901,Z3546,Z3546⟩⟩,⟨⟨Z879,(R (R Z4841 u12 12) u76 76),Z879,Z879⟩,⟨Z1763,Z5397,Z1763,Z1763⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6192,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3750,Z7151,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,Z7251,(R u1 Z16 1)⟩,⟨Z973,(R (R Z4864 u12 12) u76 76),Z973,Z973⟩,⟨(R (R Z1842 u35 35) u52 52),Z5437,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 Z2694 116),Z6254,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z289,(R Z4168 u84 84),Z7627,Z289⟩,⟨Z1183,Z5040,Z1183,Z1183⟩,⟨Z2031,(R Z5624 u127 127),Z2031,Z2031⟩,⟨(R u121 Z2964 121),Z6524,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,(R Z4648 u127 127),Z473,Z473⟩,⟨Z1388,(R (R Z5164 u84 84) u127 127),Z1388,Z1388⟩,⟨Z2248,(R Z5778 u127 127),Z2248,Z2248⟩,⟨Z3382,(R Z6796 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4792 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,Z5317,Z1606,Z1606⟩,⟨Z2426,Z6018,Z2426,Z2426⟩,⟨Z3596,Z6963,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7358,(R u1 Z37 1)⟩,⟨Z1050,(R (R Z4884 u12 12) u76 76),Z1050,Z1050⟩,⟨Z1893,Z5481,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6368 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4316,Z7758,(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z5068 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z5654,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z6584 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4737 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1412,Z5198,Z1412,Z1412⟩,⟨Z2282,Z5817,Z2282,Z2282⟩,⟨Z3441,Z6835,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4809 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5350,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2459,(R Z6082 u104 104),Z2459,Z2459⟩,⟨Z3665,(R Z7086 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4008 u12 12) u76 76),(R Z7519 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z4920 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1923,Z5517,Z1923,Z1923⟩,⟨(R Z2850 u56 56),Z6416,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4431,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1302,(R Z5096 u84 84),Z1302,Z1302⟩,⟨Z2169,(R Z5686 u127 127),Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z6672,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,(R (R (R Z4754 u12 12) u76 76) u84 84),Z620,Z620⟩,⟨Z1484,Z5239,Z1484,Z1484⟩,⟨Z2326,Z5853,Z2326,Z2326⟩,⟨Z3509,(R Z6887 u82 82),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4828 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,Z5377,Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z6148,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7125,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4052 u84 84),Z7568,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z4962,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5596,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6472,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z404 1),Z4528,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1363,(R Z5129 u84 84),Z1363,Z1363⟩,⟨(R u99 Z2220 99),(R Z5737 u127 127),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3322,Z6737,Z3322,Z3322⟩⟩,⟨⟨Z650,(R (R Z4774 u12 12) u76 76),Z650,Z650⟩,⟨Z1577,Z5285,Z1577,Z1577⟩,⟨(R u126 Z2390 126),(R Z5976 u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩,⟨⟨Z917,(R (R Z4845 u12 12) u76 76),Z917,Z917⟩,⟨(R u99 Z1799 99),(R Z5407 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6202,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3757,Z7167,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7267 u104 104),(R u65 Z21 65)⟩,⟨Z981,(R (R Z4869 u12 12) u76 76),Z981,Z981⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5443,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6272,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z293,Z4196,Z7656,Z293⟩,⟨(R Z1206 u56 56),Z5052,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2053 u56 56),Z5632,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6538,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z485,Z4688,Z485,Z485⟩,⟨Z1392,(R Z5170 u84 84),Z1392,Z1392⟩,⟨Z2256,(R Z5788 u127 127),Z2256,Z2256⟩,⟨Z3388,Z6806,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4797 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),Z5322,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2431,Z6032,Z2431,Z2431⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7493 u82 82),(R u1 Z41 1)⟩,⟨Z1056,(R (R Z4889 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1898,Z5488,Z1898,Z1898⟩,⟨Z2761,(R (R Z6382 u82 82) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),Z4340,Z7772,(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5073 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5662 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6598,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z532,(R (R Z4741 u12 12) u76 76),Z532,Z532⟩,⟨Z1427,Z5203,Z1427,Z1427⟩,⟨(R Z2291 u76 76),Z5826,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3451,Z6842,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4814 u12 12) u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1723,Z5354,Z1723,Z1723⟩,⟨(R u80 Z2484 80),Z6100,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3677,(R Z7092 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4016 u12 12) u76 76),(R Z7531 u82 82),(R Z162 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4930,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z5534,Z1931,Z1931⟩,⟨(R u120 Z2857 120),(R Z6430 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4447,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5106 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2177,Z5696,Z2177,Z2177⟩,⟨(R u64 Z3220 64),(R Z6688 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z626,(R (R (R Z4758 u12 12) u76 76) u84 84),Z626,Z626⟩,⟨(R Z1495 u94 94),(R Z5246 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,Z5864,Z2336,Z2336⟩,⟨Z3521,Z6891,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4832 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5383,Z1755,Z1755⟩,⟨(R u121 Z2550 121),Z6168,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3729,Z7133,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4108,Z7588,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z5606,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6484,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4556,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5142 u84 84),Z1373,Z1373⟩,⟨(R u99 Z2226 99),(R Z5749 u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3339,Z6744,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4778 u12 12) u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1581,Z5292,Z1581,Z1581⟩,⟨Z2396,Z5986,Z2396,Z2396⟩,⟨Z3570,Z6920,Z3570,Z3570⟩⟩,⟨⟨Z940,(R (R Z4850 u12 12) u76 76),Z940,Z940⟩,⟨(R u99 Z1808 99),(R Z5414 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2643 116),(R Z6216 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3778,(R Z7203 u82 82),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,Z7320,(R u65 Z29 65)⟩,⟨(R Z992 u52 52),(R (R Z4874 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1859,Z5455,Z1859,Z1859⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6292,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z297,Z4247,Z7708,Z297⟩,⟨(R u120 Z1217 120),(R Z5058 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2086 57),Z5641,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z6552 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4716,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1396,(R (R Z5177 u84 84) u127 127),Z1396,Z1396⟩,⟨Z2269,Z5796,Z2269,Z2269⟩,⟨Z3415,(R Z6813 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4801 u12 12) u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1659,(R Z5339 u127 127),Z1659,Z1659⟩,⟨Z2440,(R Z6048 u82 82),Z2440,Z2440⟩,⟨Z3632,Z6995,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3976 u12 12) u76 76),(R Z7504 u82 82),(R u65 Z62 65)⟩,⟨Z1067,(R (R Z4896 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1903,(R Z5498 u127 127),Z1903,Z1903⟩,⟨(R Z2769 u118 118),(R Z6390 u82 82),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4363,Z7812,(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5081 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,Z5673,Z2140,Z2140⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6610 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4745 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5221 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2295,(R Z5837 u127 127),Z2295,Z2295⟩,⟨Z3458,Z6848,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4819 u12 12) u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1734,(R Z5362 u127 127),Z1734,Z1734⟩,⟨Z2507,Z6122,Z2507,Z2507⟩,⟨Z3692,Z7098,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4024 u12 12) u76 76),(R Z7542 u82 82),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z4950,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5562,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6440,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4467 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1337 u94 94),(R (R Z5114 u84 84) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2186,Z5715,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6708,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z632,(R (R (R Z4762 u12 12) u76 76) u84 84),Z632,Z632⟩,⟨Z1499,(R Z5257 u127 127),Z1499,Z1499⟩,⟨Z2346,Z5954,Z2346,Z2346⟩,⟨Z3531,(R Z6896 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4837 u12 12) u76 76) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1759,Z5391,Z1759,Z1759⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6182,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3737,Z7146,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,(R Z4121 u84 84),Z7593,Z267⟩,⟨(R u71 Z1165 71),Z5000,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z5610,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6496,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z5150 u84 84),Z1377,Z1377⟩,⟨Z2234,Z5759,Z2234,Z2234⟩,⟨Z3355,Z6754,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1590,Z5301,Z1590,Z1590⟩,⟨Z2407,Z5996,Z2407,Z2407⟩,⟨Z3577,Z6924,Z3577,Z3577⟩⟩,⟨⟨Z958,(R (R Z4854 u12 12) u76 76),Z958,Z958⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5423,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6224,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3784,Z7221,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36805 ok36805)
