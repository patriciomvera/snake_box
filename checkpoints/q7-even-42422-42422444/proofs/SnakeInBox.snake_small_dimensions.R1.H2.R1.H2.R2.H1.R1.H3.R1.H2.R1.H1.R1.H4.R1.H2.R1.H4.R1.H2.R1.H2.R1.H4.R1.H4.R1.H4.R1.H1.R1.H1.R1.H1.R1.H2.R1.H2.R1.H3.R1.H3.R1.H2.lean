import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s18321 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8043681236124437119030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3959873587) (lf 128108474179749) (lf 83568521281560)) (node (node (lf 1543675923) (lf 918844280784126024) (lf 1543675923) (lf 1543675923)) (lf 12953575611) (lf 2040053) (lf 8264916049926136627228)) (node (node (lf 119859250954395) (lf 134702523547656) (lf 119859250954395) (lf 119859250954395)) (lf 128106595131529) (lf 3293467) (lf 1116987273641295912)) (node (node (lf 125355869642914) (lf 1044925283435839508) (lf 125355869642914) (lf 125355869642914)) (lf 66526426865689) (lf 3285391) (lf 900814489111822380))) (node (node (node (lf 4630814725) (lf 8412724203990356328502) (lf 4630814725) (lf 4630814725)) (lf 105015777091735) (lf 136904835916005) (lf 8412553050711841521688)) (node (node (lf 29139004497941) (lf 8634085142770878251080) (lf 29139004497941) (lf 29139004497941)) (lf 9445602264933595545760) (lf 2105581) (lf 7527091322972686172188)) (node (node (lf 846764701413179532) (lf 1103489671851704356) (lf 846764701413179532) (lf 846764701413179532)) (lf 44535388872717) (lf 3260715) (lf 1116992771199516712)) (node (node (lf 1333091880732508168) (lf 1044928583044513828) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 794715) (lf 3187075) (lf 8412724198492798189612))) (node (node (node (lf 9740061028098481635332) (lf 1053944574500307002) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1531963) (lf 1071986469458690218) (lf 8633995044390051610648)) (node (node (lf 12282159251) (lf 9150621000632472748108) (lf 12282159251) (lf 12282159251)) (lf 97926090784102505085681668) (lf 2105537) (lf 8043681221830785957916)) (node (node (lf 15100813469) (lf 134705073340504) (lf 15100813469) (lf 15100813469)) (lf 6510223437) (lf 3440955) (lf 119852807913512)) (node (node (lf 26941055131685) (lf 127556503666756) (lf 26941055131685) (lf 26941055131685)) (lf 53332690018385) (lf 702645107438092312) (lf 981890277923356724))) (node (node (node (lf 95118293049477) (lf 8633995066380284166208) (lf 95118293049477) (lf 95118293049477)) (lf 12685107373) (lf 16040935654) (lf 774704900767809564)) (node (node (lf 101715094446217) (lf 8412724223781565628506) (lf 101715094446217) (lf 101715094446217)) (lf 15503794375) (lf 3293449) (lf 8486484144393913319452)) (node (node (lf 15235113123) (lf 1044943974328483848) (lf 15235113123) (lf 15235113123)) (lf 5973385285) (lf 3277139) (lf 1008900880973856812)) (node (lf 4228259887) (lf 6778806339) (lf 83568521183256) (lf 136347495596084)))) (node (node (node (node (lf 1335443) (lf 8043699250522946633782) (lf 1335443) (lf 1335443)) (lf 12550824099) (lf 9003074083391570215076) (lf 1053925882802372632)) (node (node (lf 10134659219) (lf 1008916274136907848) (lf 10134659219) (lf 10134659219)) (lf 1581121) (lf 7986798647) (lf 819740897712701468)) (node (node (lf 18143888236565) (lf 1103469879702585366) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 3277089) (lf 5637570600)) (node (node (lf 56628540153895) (lf 828750302432985110) (lf 56628540153895) (lf 56628540153895)) (lf 66526426767385) (lf 3482023) (lf 918828887621337132))) (node (node (node (lf 11074117765) (lf 9150620988537844842550) (lf 11074117765) (lf 11074117765)) (lf 855785096552530070) (lf 136355080093896) (lf 8412580072309605793816)) (node (node (lf 83418980732527781374738436) (lf 981896874993287244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5570601027) (lf 1941693) (lf 837755298235498524)) (node (node (lf 4228112411) (lf 134705745100848) (lf 4228112411) (lf 4228112411)) (lf 130305886822541) (lf 3440941) (lf 1053944574500093992)) (node (node (lf 90067113590792198824411146) (lf 127555698196516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 794709) (lf 702645106632753159) (lf 8634103141776224976940))) (node (node (node (lf 110511187370117) (lf 8412724206189379584058) (lf 110511187370117) (lf 110511187370117)) (lf 105016045559979) (lf 15906726117) (lf 1026904284635758616)) (node (node (lf 13745439023113) (lf 1053962166686400596) (lf 13745439023113) (lf 13745439023113)) (lf 112713432342661) (lf 3260675) (lf 918820091528314908)) (node (node (lf 15101075617) (lf 828744803935240200) (lf 15101075617) (lf 15101075617)) (lf 15101206733) (lf 3309887) (lf 136347495596072)) (node (node (lf 1351106279510458404) (lf 1044949475913236548) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6510288929) (lf 702645110390882328) (lf 109956800512052))) (node (node (node (lf 9961593105864873558022) (lf 1035933474257272896) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 12684992669) (lf 24696717360) (lf 918820090991149084)) (node (node (lf 828746454143238280) (lf 9150621008329054142554) (lf 828746454143238280) (lf 828746454143238280)) (lf 48933166964805) (lf 3326221) (lf 8634085118581622439964)) (node (node (lf 29140078370853) (lf 828750301761896460) (lf 29140078370853) (lf 29140078370853)) (lf 14967005383) (lf 3490145) (lf 819749695819005996)) (node (lf 7449600047) (lf 15369789635) (lf 774702702281457688) (lf 1053965465221333044)))) (node (node (node (node (lf 872488965) (lf 1008906378532257846) (lf 872488965) (lf 872488965)) (lf 169328347856916) (lf 128108608643271) (lf 819738700702728216)) (node (node (lf 10403111059) (lf 1117002666804412488) (lf 10403111059) (lf 10403111059)) (lf 175926222913568) (lf 206716307161176) (lf 85767544537116)) (node (node (lf 2214830101) (lf 1103472079396962336) (lf 2214830101) (lf 2214830101)) (lf 129207314784459) (lf 3162407) (lf 136347495333928)) (node (node (lf 12215181474) (lf 1044926383752790048) (lf 12215181474) (lf 12215181474)) (lf 6107586587) (lf 3252619) (lf 1008900880974118956))) (node (node (node (lf 13221798021) (lf 8043681238323460374586) (lf 13221798021) (lf 13221798021)) (lf 136902151184567) (lf 1630363545429098538) (lf 900803493995544600)) (node (node (lf 83572884127876) (lf 1053954470104957004) (lf 83572884127876) (lf 83572884127876)) (lf 14161584323) (lf 17248805055) (lf 7379562406379015110684)) (node (node (lf 53328528777241) (lf 134704134553680) (lf 53328528777241) (lf 53328528777241)) (lf 1062962225558880396) (lf 3391797) (lf 1026926274868150312)) (node (node (lf 129205167038635) (lf 1044931881713664038) (lf 129205167038635) (lf 129205167038635)) (lf 696349) (lf 819738698689216519) (lf 918834384642424884))) (node (node (node (lf 614411) (lf 9150620990736868098106) (lf 614411) (lf 614411)) (lf 105015911211163) (lf 15906676909) (lf 8265123213309972791320)) (node (node (lf 18143619751945) (lf 1053965465221333076) (lf 18143619751945) (lf 18143619751945)) (lf 918844288368394372) (lf 3482023) (lf 8633995046589074866204)) (node (node (lf 2886000675) (lf 828753600028393480) (lf 2886000675) (lf 2886000675)) (lf 1794259) (lf 3440961) (lf 1117015860944044072)) (node (lf 97318390292645) (lf 141302345490641) (lf 8633778871607937433624) (lf 112155823800372))) (node (node (node (lf 1712269) (lf 8412697187890150195264) (lf 1712269) (lf 1712269)) (lf 35738356244527) (lf 1666396739890462770) (lf 1026906483658653724)) (node (node (lf 50031738724379) (lf 8634112177562782056544) (lf 50031738724379) (lf 50031738724379)) (lf 48933166948361) (lf 3227925) (lf 94561490010152)) (node (node (lf 55528894308389) (lf 1044931879968833548) (lf 55528894308389) (lf 55528894308389)) (lf 14899888278) (lf 3424613) (lf 8264979109117012951084)) (node (lf 4362477613) (lf 15504007331) (lf 8264916047727113371672) (lf 837769591886659638)))) (node (node (node (node (lf 2483134469) (lf 1116992771199762486) (lf 2483134469) (lf 2483134469)) (lf 11437512784544503578662) (lf 1071984270166999238) (lf 8486322012608304431128)) (node (node (lf 7748434236364146507923) (lf 8634058121173113978952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 141300197695665) (lf 140754200461496) (lf 1053928081825628188)) (node (node (lf 720662262378037388) (lf 134700912541728) (lf 720662262378037388) (lf 720662262378037388)) (lf 128657491845314) (lf 3424553) (lf 100061195714600)) (node (node (lf 22542605918217) (lf 1044949473497317408) (lf 22542605918217) (lf 22542605918217)) (lf 122060489244874) (lf 3449251) (lf 1116987273641623596))) (node (node (node (lf 319495) (lf 981886979388637242) (lf 319495) (lf 319495)) (lf 136352328261814) (lf 131407411962059) (lf 9150485864056349065240)) (node (node (lf 10256632912558071889926) (lf 8412724216084984234060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1613893) (lf 17181687998) (lf 8412580074508629049372)) (node (node (lf 10805813401) (lf 134705745264708) (lf 10805813401) (lf 10805813401)) (lf 5302214727) (lf 3359031) (lf 1008916274136809512)) (node (node (lf 128655344107691) (lf 1044931881982099498) (lf 128655344107691) (lf 128655344107691)) (lf 15101321435) (lf 1008906378532012043) (lf 102260219002932))) (node (node (node (lf 9887797121270128132100) (lf 9150485886046581620800) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 855787295844155546) (lf 7449960551) (lf 8634085116382599184408)) (node (node (lf 101715094462613) (lf 1117018059967332436) (lf 101715094462613) (lf 101715094462613)) (lf 1630279) (lf 3178761) (lf 1035913683047972892)) (node (node (lf 11476983971) (lf 101164197281800) (lf 11476983971) (lf 11476983971)) (lf 14698569875) (lf 3547567) (lf 819749693805723692)) (node (lf 8707709974640019669132) (lf 140752589553824) (lf 819738698689347608) (lf 123151745450036))) (node (node (node (lf 1450145) (lf 8634085138372831739968) (lf 1450145) (lf 1450145)) (lf 96111964126363120197550110) (lf 1859795) (lf 7379472334386467536924)) (node (node (lf 120409073885339) (lf 9150639029324633423974) (lf 120409073885339) (lf 120409073885339)) (lf 110514274869385) (lf 3227927) (lf 94563637493800)) (node (node (lf 88255274378863047984037892) (lf 828747003763834900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 66526963769429) (lf 3359083) (lf 8043645201829859950636)) (node (lf 1466419) (lf 195719848542276) (lf 819738698689445912) (lf 8043645207327418089526))))) (node (node (node (node (node (lf 1204357) (lf 8265042165009354391606) (lf 1204357) (lf 1204357)) (lf 12550856883) (lf 9003074085041039229124) (lf 981868287690702872)) (node (node (lf 1812111379) (lf 8043699260418551283784) (lf 1812111379) (lf 1812111379)) (lf 12953575607) (lf 2007269) (lf 8412490002516081475612)) (node (node (lf 981886983818403986) (lf 134705744773128) (lf 981886983818403986) (lf 981886983818403986)) (lf 128107132035209) (lf 3178785) (lf 102258474123304)) (node (node (lf 125355399856260) (lf 1044926382947483668) (lf 125355399856260) (lf 125355399856260)) (lf 66526963769417) (lf 3408241) (lf 8043681230626878980140))) (node (node (node (lf 11074084997) (lf 8486511180285328752694) (lf 11074084997) (lf 11074084997)) (lf 105015642841255) (lf 128108608659657) (lf 7379562404179991855128)) (node (node (lf 46731190542357) (lf 9150593976835685220424) (lf 46731190542357) (lf 46731190542357)) (lf 9445602264933595480224) (lf 2105533) (lf 819740899725983772)) (node (node (lf 2214846491) (lf 1103496268921569316) (lf 2214846491) (lf 2214846491)) (lf 130305886871749) (lf 3309867) (lf 102260219002920)) (node (node (lf 1333091880732491784) (lf 828759099465662500) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 745557) (lf 3219847) (lf 8486511174787770613804))) (node (node (node (lf 9740205143286557491204) (lf 1116994970223018042) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1414164371814629418) (lf 1071986469458493610) (lf 9150503878454858579992)) (node (node (lf 100065759912082) (lf 1008926169741606996) (lf 100065759912082) (lf 100065759912082)) (lf 125907571876035) (lf 17249018081) (lf 8265042150715703230492)) (node (node (lf 123708011454621) (lf 16443572312) (lf 123708011454621) (lf 123708011454621)) (lf 6510223433) (lf 3473723) (lf 123151745450024)) (node (node (lf 26941055131661) (lf 127557308973136) (lf 26941055131661) (lf 26941055131661)) (lf 53332690018337) (lf 702645108243398680) (lf 1008911876090232884))) (node (node (node (lf 112710479093893) (lf 981890277923520576) (lf 112710479093893) (lf 112710479093893)) (lf 12685107357) (lf 24696963152) (lf 85765396955164)) (node (node (lf 101715631349897) (lf 8486511200076538052698) (lf 101715631349897) (lf 101715631349897)) (lf 15503777987) (lf 3178765) (lf 8634058096983858167836)) (node (node (lf 8338730055520019054755) (lf 127552476348424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5973385237) (lf 3342675) (lf 1026915279751774252)) (node (lf 3154468903) (lf 7181492323) (lf 1008889885857480728) (lf 1008926169741606964)))) (node (node (node (node (lf 1597587) (lf 8265060179407863906358) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 9003074085041038983332) (lf 1116976278525083672)) (node (node (lf 10403094675) (lf 1026930672914825288) (lf 10403094675) (lf 10403094675)) (lf 35738356162593) (lf 2039929) (lf 864776894657495068)) (node (node (lf 18143888236557) (lf 1103472078725873686) (lf 18143888236557) (lf 18143888236557)) (lf 58829979623499) (lf 3227941) (lf 123151745187880)) (node (node (lf 88858040197222780681601030) (lf 828750302701420570) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12691792317210304249880) (lf 3539313) (lf 8265060173910305767468))) (node (node (node (lf 13221601413) (lf 864793388674187322) (lf 13221601413) (lf 13221601413)) (lf 828762948696850582) (lf 136355080077512) (lf 8486367048604578218008)) (node (node (lf 86321931657363) (lf 1008918473160163404) (lf 86321931657363) (lf 86321931657363)) (lf 5033746499) (lf 140753864851644) (lf 8043618171436002656284)) (node (node (lf 4228112407) (lf 134703329247300) (lf 4228112407) (lf 4228112407)) (lf 1062963875027697860) (lf 3457325) (lf 918839882200645672)) (node (node (lf 90068884478223274941366282) (lf 7674728330355460833316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 794701) (lf 702645106632753163) (lf 9150611975841031946284))) (node (node (node (lf 106507) (lf 8486511182484352008250) (lf 106507) (lf 106507)) (lf 105016045559963) (lf 15906726093) (lf 1035911484024717336)) (node (node (lf 48929945346069) (lf 1117012562409111636) (lf 48929945346069) (lf 48929945346069)) (lf 125907571875973) (lf 3293443) (lf 8043699236229295472668)) (node (node (lf 1008911880453062808) (lf 828750301493461000) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 15101206729) (lf 3350935) (lf 1008926169741606952)) (node (node (lf 1351106279510458380) (lf 127556502880324) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6510223393) (lf 8043483061248158040088) (lf 981894675969933364))) (node (node (node (lf 1155209) (lf 1053947873035190336) (lf 1155209) (lf 1155209)) (lf 864795044787617948) (lf 974947) (lf 85767544438812)) (node (node (lf 828750302635278472) (lf 8486529217773582450784) (lf 828750302635278472) (lf 828750302635278472)) (lf 40136939708425) (lf 3162383) (lf 9150593952646429409308)) (node (node (lf 24741763391493) (lf 1044925282898968588) (lf 24741763391493) (lf 24741763391493)) (lf 14967005335) (lf 3514795) (lf 8043600165833586163756)) (node (lf 1450033) (lf 15369789603) (lf 6715389545532692463640) (lf 1117015860944044084)))) (node (node (node (node (lf 1409359877) (lf 1026920777310175286) (lf 1409359877) (lf 1409359877)) (lf 1387137825643986964) (lf 131407277777095) (lf 8043600154838469885976)) (node (node (lf 12013723795) (lf 8265123239698251857992) (lf 12013723795) (lf 12013723795)) (lf 106115691389105) (lf 25233924184) (lf 981870486713958428)) (node (node (lf 2214830093) (lf 134702523744288) (lf 2214830093) (lf 2214830093)) (lf 129207314768067) (lf 3211559) (lf 837769590141796392)) (node (node (lf 15436406946) (lf 1044931881311010848) (lf 15436406946) (lf 15436406946)) (lf 122610245066907) (lf 3375481) (lf 1026915279752036396))) (node (node (node (lf 7231862348606289805445) (lf 8265042167208377647162) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 136901614297241) (lf 1630361895557480490) (lf 8043681219631762702360)) (node (node (lf 85772108734596) (lf 1117004865827668044) (lf 85772108734596) (lf 85772108734596)) (lf 15235326147) (lf 16040845503) (lf 864776895999770652)) (node (node (lf 53330676293661) (lf 134705074077790) (lf 53330676293661) (lf 53330676293661)) (lf 1062963875027648652) (lf 3424565) (lf 1053947873035026472)) (node (node (lf 129205167022243) (lf 101166210547750) (lf 129205167022243) (lf 129205167022243)) (lf 630813) (lf 819738698689216523) (lf 100061195714612))) (node (node (node (lf 1155085) (lf 900825484228100160) (lf 1155085) (lf 1155085)) (lf 102816351084699) (lf 15906480301) (lf 8412697165899917639704)) (node (node (lf 48930482233365) (lf 1117015860944044116) (lf 48930482233365) (lf 48930482233365)) (lf 1026930679425286276) (lf 3514795) (lf 981870486714220572)) (node (node (lf 11476967587) (lf 1044926382142177288) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 3473729) (lf 1053967664244621352)) (node (lf 95119232770189) (lf 140752589668560) (lf 9150287705672744402968) (lf 1008918473160097844))) (node (node (node (lf 1319049) (lf 8634058116775067467840) (lf 1319049) (lf 1319049)) (lf 35738356244511) (lf 2007267) (lf 1053928081825529884)) (node (node (lf 85232590831888008332066826) (lf 9150621011627589025888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 48933703852041) (lf 3277077) (lf 819749693805658152)) (node (node (lf 55528088969221) (lf 101164465717260) (lf 55528088969221) (lf 55528088969221)) (lf 14094483606) (lf 3457381) (lf 8412553061706957799468)) (node (lf 4362477609) (lf 15772442819) (lf 8412490000317058220056) (lf 8264979114614571089974)))) (node (node (node (node (lf 4630618117) (lf 8265123229802647207990) (lf 4630618117) (lf 4630618117)) (lf 11437512784544503578646) (lf 1071984270166999206) (lf 8633895965198249279512)) (node (node (lf 1220629) (lf 9150566955237920948296) (lf 1220629) (lf 1220629)) (lf 141300197695649) (lf 136905574121656) (lf 1116978477548339228)) (node (node (lf 846764701413228692) (lf 1103503965234642976) (lf 846764701413228692) (lf 846764701413228692)) (lf 1679437) (lf 3457321) (lf 1008906378532012072)) (node (node (lf 26940786663433) (lf 127554086961184) (lf 26940786663433) (lf 26940786663433)) (lf 122060489244826) (lf 3473785) (lf 8265123224305089069100))) (node (node (node (lf 581639) (lf 1008908577555513402) (lf 581639) (lf 581639)) (lf 136351858475160) (lf 131407411962027) (lf 918817892505059352)) (node (node (lf 100615582834835) (lf 8486511192379956658252) (lf 100615582834835) (lf 100615582834835)) (lf 55530505183301) (lf 15973728446) (lf 8633941003393546321948)) (node (node (lf 106113677893785) (lf 134705745281094) (lf 106113677893785) (lf 106113677893785)) (lf 1712209) (lf 3522871) (lf 112155823800360)) (node (node (lf 1053944578930204834) (lf 101166881636400) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1843423) (lf 123151745449991) (lf 1008908577555300404))) (node (node (node (lf 11611119757) (lf 918839882737614912) (lf 11611119757) (lf 11611119757)) (lf 846779546229620890) (lf 7449960527) (lf 9150593950447406153752)) (node (node (lf 88520954929289) (lf 1053968763756265556) (lf 88520954929289) (lf 88520954929289)) (lf 12027628456416746422278) (lf 3211529) (lf 1053928081825890332)) (node (node (lf 12013854883) (lf 127555697967112) (lf 12013854883) (lf 12013854883)) (lf 5973385299) (lf 3342661) (lf 864785690750517292)) (node (lf 8707709976289488437388) (lf 1859683) (lf 837753097467265048) (lf 125351037141044))) (node (node (node (lf 1712289) (lf 9150593972437638709312) (lf 1712289) (lf 1712289)) (lf 11732417495893935570990) (lf 1859763) (lf 7527046286976412385308)) (node (node (lf 120409073868947) (lf 1103464381204840456) (lf 120409073868947) (lf 120409073868947)) (lf 128107132035271) (lf 3490073) (lf 981879282806915112)) (node (node (lf 125905692565667) (lf 828750302298767380) (lf 125905692565667) (lf 125905692565667)) (lf 53332287332377) (lf 3391851) (lf 8265006130714777223212)) (node (lf 3691421747) (lf 195719848542244) (lf 864774695634239512) (lf 8265006136212335362102))))) (node (node (node (node (node (lf 1335429) (lf 9150485880549023481910) (lf 1335429) (lf 1335429)) (lf 12282388643) (lf 9003074085041039229092) (lf 1008889885857579032)) (node (node (lf 5570207763) (lf 8265060189303468556360) (lf 5570207763) (lf 5570207763)) (lf 12819325111) (lf 8121147495) (lf 8486276978811053899804)) (node (node (lf 119859250946194) (lf 1103472078054785036) (lf 119859250946194) (lf 119859250946194)) (lf 936859236700815496) (lf 3211553) (lf 105557411659816)) (node (node (lf 125355869642884) (lf 101165002588180) (lf 125355869642884) (lf 125355869642884)) (lf 53332287234073) (lf 3441009) (lf 8265042159511796252716))) (node (node (node (lf 13221568645) (lf 8634085132875273601078) (lf 13221568645) (lf 13221568645)) (lf 105015642841239) (lf 136904835915977) (lf 864774696976515096)) (node (node (lf 46732801155093) (lf 9150611991234194735176) (lf 46732801155093) (lf 46732801155093)) (lf 9445602264933327044768) (lf 2007277) (lf 8043600157037493141532)) (node (node (lf 2214846487) (lf 134705745002532) (lf 2214846487) (lf 2214846487)) (lf 112713566560397) (lf 3375405) (lf 1008908577555300392)) (node (node (lf 1400875) (lf 1044931881579446308) (lf 1400875) (lf 1400875)) (lf 745549) (lf 3416479) (lf 8634085127377715462188))) (node (node (node (lf 9740205152082650513412) (lf 8265123232001670463546) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1414164371814629402) (lf 1062978719843958954) (lf 981868287690965016)) (node (node (lf 1253401) (lf 1026940568519524436) (lf 1253401) (lf 1253401)) (lf 125907840311491) (lf 17249018049) (lf 8412616103305648078876)) (node (node (lf 12953329817) (lf 134705745477726) (lf 12953329817) (lf 12953329817)) (lf 123709085556937) (lf 3211583) (lf 125351037141032)) (node (node (lf 24741897609229) (lf 15570763864) (lf 24741897609229) (lf 24741897609229)) (lf 53332689952801) (lf 6715317487938654404632) (lf 1026926274868150324))) (node (node (node (lf 112711552966797) (lf 1008911876090396736) (lf 112711552966797) (lf 112711552966797)) (lf 12953559213) (lf 24696963120) (lf 819740897712603164)) (node (node (lf 6789122479188201341064) (lf 8634085152666482901082) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 126457260597442) (lf 3195149) (lf 8412724189696705167388)) (node (node (lf 1351717) (lf 828743704692031500) (lf 1351717) (lf 1351717)) (lf 48933972254741) (lf 3277145) (lf 1116987273641361452)) (node (lf 7449468971) (lf 15504023779) (lf 1026904284635398168) (lf 1026943867054456884)))) (node (node (node (node (lf 1597603) (lf 8633995060882726027318) (lf 1597603) (lf 1597603)) (lf 837769598262853778) (lf 1892455) (lf 7084369463003828371480)) (node (node (lf 12013707411) (lf 1035937872303784008) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 206716307161176) (lf 900805692213329948)) (node (node (lf 15944730714125) (lf 134705744887830) (lf 15944730714125) (lf 15944730714125)) (lf 120410282221763) (lf 3260709) (lf 125351036878888)) (node (node (lf 88859811120685952352403462) (lf 738678305724858400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1794139) (lf 3359091) (lf 8633995055385167888428))) (node (node (node (lf 11074183301) (lf 8265006138411358617658) (lf 11074183301) (lf 11074183301)) (lf 855784546461073558) (lf 1925227) (lf 8633941001194523066392)) (node (node (lf 86321931657349) (lf 1026932871938080844) (lf 86321931657349) (lf 86321931657349)) (lf 13356277955) (lf 17248936159) (lf 8264979100320919928860)) (node (node (lf 1318945) (lf 134703463465030) (lf 1318945) (lf 1318945)) (lf 936861435992506508) (lf 3522861) (lf 105558753935400)) (node (node (lf 102815948431523) (lf 1044949473765752868) (lf 102815948431523) (lf 102815948431523)) (lf 794653) (lf 83565568262151) (lf 9150620983040286703660))) (node (node (node (lf 221195) (lf 8634085135074296856634) (lf 221195) (lf 221195)) (lf 105015911276715) (lf 15906726061) (lf 1053925882802634776)) (node (node (lf 18143619768329) (lf 1026943867054456916) (lf 18143619768329) (lf 18143619768329)) (lf 125907840311429) (lf 3326211) (lf 8265060165114212745244)) (node (node (lf 2617548835) (lf 828752500516749320) (lf 2617548835) (lf 2617548835)) (lf 123159329734856) (lf 3375425) (lf 1026943867054456872)) (node (node (lf 1351104630041640972) (lf 127556637098054) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 53332287299617) (lf 8264843990133075312664) (lf 1008916274136809524))) (node (node (node (lf 1319053) (lf 1116998268757901376) (lf 1319053) (lf 1319053)) (lf 1564735) (lf 974899) (lf 981870486713860124)) (node (node (lf 828750302635262088) (lf 8634103170363527299168) (lf 828750302635262088) (lf 828750302635262088)) (lf 48933166964745) (lf 3178773) (lf 8634103132980131954716)) (node (node (lf 55528357437477) (lf 1044926382410612748) (lf 55528357437477) (lf 55528357437477)) (lf 14966907031) (lf 3375461) (lf 8264961094718503436332)) (node (lf 35737416605737) (lf 15772475619) (lf 7084324427007554584600) (lf 1117018059967332404)))) (node (node (node (node (lf 2483101701) (lf 1035927976699134006) (lf 2483101701) (lf 2483101701)) (lf 169328347742228) (lf 131407277777063) (lf 8264961083723387158552)) (node (node (lf 12013756563) (lf 8412697192288196706376) (lf 12013756563) (lf 12013756563)) (lf 106115691389089) (lf 141303956185273) (lf 1008892084880834588)) (node (node (lf 86322065875085) (lf 1103489671583268896) (lf 86322065875085) (lf 86322065875085)) (lf 119860459299010) (lf 3227943) (lf 864791188308672552)) (node (node (lf 15436529831) (lf 101165807894560) (lf 15436529831) (lf 15436529831)) (lf 122610245001371) (lf 3408249) (lf 1035922479140995116))) (node (node (node (lf 73735) (lf 918836584202731578) (lf 73735) (lf 73735)) (lf 136902151184537) (lf 130307900334251) (lf 8265042148516679974936)) (node (node (lf 1237015) (lf 8265123241897275113548) (lf 1237015) (lf 1237015)) (lf 13624729795) (lf 17181819102) (lf 8043645193033766928412)) (node (node (lf 53330676293657) (lf 16443572408) (lf 53330676293657) (lf 53330676293657)) (lf 5436465223) (lf 3473717) (lf 109956800512040)) (node (node (lf 102266125508770) (lf 127555698212902) (lf 102266125508770) (lf 102266125508770)) (lf 1826911) (lf 123151745187847) (lf 1008906378532012084))) (node (node (node (lf 9887652997285959254020) (lf 8043681241621995257920) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 855787295844221098) (lf 1067481769849749676) (lf 8412724187497681911832)) (node (node (lf 48929945329673) (lf 1035953265466703956) (lf 48929945329673) (lf 48929945329673)) (lf 1026932878448541828) (lf 3547567) (lf 1008892084881096732)) (node (node (lf 12013838499) (lf 828759097586614280) (lf 12013838499) (lf 12013838499)) (lf 1728659) (lf 3506497) (lf 1117018059967332392)) (node (lf 8707709976289488486564) (lf 140752589668512) (lf 774702701744554008) (lf 1035940071326974004))) (node (node (node (lf 1450121) (lf 8412724209487914467392) (lf 1450121) (lf 1450121)) (lf 35738356211759) (lf 2007251) (lf 774704901304713244)) (node (node (lf 102814874558611) (lf 9150639026026098540640) (lf 102814874558611) (lf 102814874558611)) (lf 12101460473106039095304) (lf 3162391) (lf 864785690750451752)) (node (node (lf 29140078338053) (lf 1044939576550342668) (lf 29140078338053) (lf 29140078338053)) (lf 122059885166742) (lf 3539301) (lf 8633913990591875072044)) (node (lf 12953460909) (lf 15772442787) (lf 8633850929201975492632) (lf 8412553067204515938358)))) (node (node (node (node (lf 2483200005) (lf 8412697182392592056374) (lf 2483200005) (lf 2483200005)) (lf 11437512780695877238806) (lf 1044962122311188646) (lf 837753099212242968)) (node (node (lf 29138736029715) (lf 8412724213885960978504) (lf 29138736029715) (lf 29138736029715)) (lf 7121298999747529801888) (lf 1153058410180968632) (lf 7084369465202851627036)) (node (node (lf 846764701413228684) (lf 134705744969760) (lf 846764701413228684) (lf 846764701413228684)) (lf 5436448843) (lf 3522857) (lf 1026920777309929512)) (node (node (lf 26940786647049) (lf 828753601907441700) (lf 26940786647049) (lf 26940786647049)) (lf 122060489179290) (lf 3506553) (lf 8412697176895033917484))) (node (node (node (lf 1122313) (lf 1026922976333430842) (lf 1122313) (lf 1122313)) (lf 1116998273120780440) (lf 131407411765419) (lf 8265060162915189489688)) (node (node (lf 10268893331) (lf 8634085144969901506636) (lf 10268893331) (lf 10268893331)) (lf 55531042054213) (lf 2105593) (lf 7527172387765978988572)) (node (node (lf 123705863938201) (lf 1103503968455868496) (lf 123705863938201) (lf 123705863938201)) (lf 5436465225) (lf 3359035) (lf 981896874993221672)) (node (node (lf 128655344099490) (lf 127555698294832) (lf 128655344099490) (lf 128655344099490)) (lf 1827035) (lf 123151745449995) (lf 918839882200645684))) (node (node (node (lf 13758603405) (lf 8043699256020504772672) (lf 13758603405) (lf 13758603405)) (lf 855786745484361882) (lf 7449960495) (lf 9150611964845915668504)) (node (node (lf 101715631349911) (lf 1117019159478976596) (lf 101715631349911) (lf 101715631349911)) (lf 12027736546106405347334) (lf 3227913) (lf 1116978477548601372)) (node (node (lf 15235080355) (lf 1044939576281907208) (lf 15235080355) (lf 15235080355)) (lf 5704933445) (lf 3162439) (lf 94563637559340)) (node (lf 3288719403) (lf 6913040483) (lf 864774695634141208) (lf 126450682986548))) (node (node (node (lf 1712305) (lf 8634103152771341254720) (lf 1712305) (lf 1712305)) (lf 11732417495893667069982) (lf 1728691) (lf 774704903452196892)) (node (node (lf 102265051635858) (lf 1103466580228128776) (lf 102265051635858) (lf 102265051635858)) (lf 114912455614601) (lf 3162395) (lf 1008900880973791272)) (node (node (lf 125905692565637) (lf 1044923084412551188) (lf 125905692565637) (lf 125905692565637)) (lf 66526426865737) (lf 3441003) (lf 8412580083304722071596)) (node (lf 3959857203) (lf 1603336999258325028) (lf 900803493190074392) (lf 8412580088802280210486))))) (node (node (node (node (node (lf 1597573) (lf 918834385179476022) (lf 1597573) (lf 1597573)) (lf 12282388627) (lf 9003056068993060733092) (lf 1026904284635496472)) (node (node (lf 1812127763) (lf 981894675970031688) (lf 1812127763) (lf 1812127763)) (lf 105565935583414) (lf 8121147447) (lf 8633850931400998748188)) (node (node (lf 1286173) (lf 134702523580428) (lf 1286173) (lf 1286173)) (lf 1044949476249731208) (lf 3244321) (lf 112155286732840)) (node (node (lf 1368103) (lf 1044939577087213588) (lf 1368103) (lf 1368103)) (lf 66526963769369) (lf 3457393) (lf 9150485875051465343020))) (node (node (node (lf 10000375941) (lf 9150593966940080570422) (lf 10000375941) (lf 10000375941)) (lf 855785096552530086) (lf 136355080093924) (lf 8265006119719660945432)) (node (node (lf 46732801187861) (lf 9150620998433449492552) (lf 46732801187861) (lf 46732801187861)) (lf 9445602263833815416992) (lf 2007229) (lf 8264961085922410414108)) (node (node (lf 4228128799) (lf 134705745018918) (lf 4228128799) (lf 4228128799)) (lf 130305886871693) (lf 3391789) (lf 1026922976333217832)) (node (node (lf 58827831877675) (lf 101166076330020) (lf 58827831877675) (lf 58827831877675)) (lf 745501) (lf 3383707) (lf 9150593961442522431532))) (node (node (node (lf 10268778629) (lf 8634058113476532584506) (lf 10268778629) (lf 10268778629)) (lf 1414162721943142426) (lf 1071985919098699946) (lf 1008889885857841176)) (node (node (lf 18143619768341) (lf 1035947767908483156) (lf 18143619768341) (lf 18143619768341)) (lf 125907840344261) (lf 17248821441) (lf 9150485866255372320796)) (node (node (lf 15100813465) (lf 828743704423596040) (lf 15100813465) (lf 15100813465)) (lf 14027432137) (lf 3244351) (lf 128649974677544)) (node (node (lf 26941055082509) (lf 1044943978355015748) (lf 26941055082509) (lf 26941055082509)) (lf 6510288977) (lf 7084252369413516525592) (lf 1053947873035026484))) (node (node (node (lf 918828892453707908) (lf 1026926274868314176) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953559197) (lf 202317522141232) (lf 864776894657396764)) (node (node (lf 720660063086346376) (lf 9150593986731289870426) (lf 720660063086346376) (lf 720660063086346376)) (lf 1646665) (lf 3244301) (lf 8486511165991677591580)) (node (node (lf 55528894275619) (lf 828747003226963980) (lf 55528894275619) (lf 55528894275619)) (lf 5704818709) (lf 3318163) (lf 7084369473998944649260)) (node (lf 4228243495) (lf 15772459235) (lf 1053925882802274328) (lf 1035951066443415604)))) (node (node (node (node (lf 106663500726404) (lf 981884780365381686) (lf 106663500726404) (lf 106663500726404)) (lf 169328347856932) (lf 13208400242012121219110) (lf 7379517368183718068248)) (node (node (lf 14161191059) (lf 1053952271081701448) (lf 14161191059) (lf 14161191059)) (lf 175926223028256) (lf 25233924214) (lf 918820090991247388)) (node (node (lf 18143888187405) (lf 134702523695130) (lf 18143888187405) (lf 18143888187405)) (lf 129206375243971) (lf 3309861) (lf 128649974415400)) (node (node (lf 127005875298467) (lf 1044925284241145888) (lf 127005875298467) (lf 127005875298467)) (lf 6107586635) (lf 3391859) (lf 981879282807242796))) (node (node (node (lf 13221666949) (lf 900822185693216826) (lf 13221666949) (lf 13221666949)) (lf 106115288719513) (lf 1630363545429098570) (lf 7527172385566955733016)) (node (node (lf 85772108734610) (lf 1035940071327039564) (lf 85772108734610) (lf 85772108734610)) (lf 13624713411) (lf 17248936127) (lf 8633913981795782049820)) (node (node (lf 35736342732825) (lf 134703731900490) (lf 35736342732825) (lf 35736342732825)) (lf 1062963875027697804) (lf 3375413) (lf 1008911876090232872)) (node (node (lf 129204227498147) (lf 828759099599880230) (lf 129204227498147) (lf 129204227498147)) (lf 696397) (lf 83565568262155) (lf 864791188308672564))) (node (node (node (lf 352267) (lf 9150593969139103825978) (lf 352267) (lf 352267)) (lf 105015911276699) (lf 15906676941) (lf 1116976278525345816)) (node (node (lf 48930482233367) (lf 1035951066443415636) (lf 48930482233367) (lf 48930482233367)) (lf 1026932878649893058) (lf 3449251) (lf 8412634117704157593628)) (node (node (lf 2885984291) (lf 1044925282630533128) (lf 2885984291) (lf 2885984291)) (lf 12470404363979179180050) (lf 3408193) (lf 1053965465221333032)) (node (lf 1351106279510409228) (lf 12986944728738332016672) (lf 8412417942723020161048) (lf 1117002666804314164))) (node (node (node (lf 1450125) (lf 8265123235300205346880) (lf 1450125) (lf 1450125)) (lf 35738356244535) (lf 811059) (lf 1008892084880736284)) (node (node (lf 1269787) (lf 9150612004428334268512) (lf 1269787) (lf 1269787)) (lf 44535120437257) (lf 3195157) (lf 9150620974244193681436)) (node (node (lf 29139809902597) (lf 1044928581433901068) (lf 29139809902597) (lf 29139809902597)) (lf 14899888326) (lf 3391845) (lf 837764094328520748)) (node (lf 3288703017) (lf 15504007363) (lf 774702704428941336) (lf 1117019159478976564)))) (node (node (node (node (lf 1409392645) (lf 1053942375477051446) (lf 1409392645) (lf 1409392645)) (lf 1499191) (lf 131407143526599) (lf 8412535036313332006936)) (node (node (lf 14161240211) (lf 8486484168583169130568) (lf 14161240211) (lf 14161240211)) (lf 106115557171377) (lf 140754200461544) (lf 1026906483658752028)) (node (node (lf 103914386186381) (lf 1103496268653133856) (lf 103914386186381) (lf 103914386186381)) (lf 128656552321218) (lf 3408169) (lf 918834384642424872)) (node (node (lf 26940786663461) (lf 1044939577892519968) (lf 26940786663461) (lf 26940786663461)) (lf 120410684874907) (lf 3424633) (lf 1053936877918912556))) (node (node (node (lf 188423) (lf 8265060181606887161914) (lf 188423) (lf 188423)) (lf 105565532897432) (lf 130307900137643) (lf 8486403077401597247512)) (node (node (lf 10256524826167014998022) (lf 8486484170782192386124) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 15235375299) (lf 17181819070) (lf 8265006121918684200988)) (node (node (lf 10625756950164884652056) (lf 134705745215550) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 7449747535) (lf 3522869) (lf 981894675969933352)) (node (node (lf 128654404575394) (lf 1044939578295173158) (lf 128654404575394) (lf 128654404575394)) (lf 15101321435) (lf 1008906378532012039) (lf 1026920777309929524))) (node (node (node (lf 9887797112474035109892) (lf 8265042170506912530496) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 855787295844221082) (lf 1957999) (lf 8486511163792654336024)) (node (node (lf 10330573015638421438472) (lf 1053967664244621396) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1026932878649892996) (lf 3383707) (lf 1026906483659014172)) (node (node (lf 15235063971) (lf 1044931879700398088) (lf 15235063971) (lf 15235063971)) (lf 14698569923) (lf 3522881) (lf 1117019159478976552)) (node (lf 8707709976289488486540) (lf 1153045214564843680) (lf 83566373699608) (lf 119852807913524))) (node (node (node (lf 1712265) (lf 8486511185782886891584) (lf 1712265) (lf 1712265)) (lf 35738356211743) (lf 2007219) (lf 6715389547731715719196)) (node (node (lf 120407060603027) (lf 9150621013826612281444) (lf 120407060603027) (lf 120407060603027)) (lf 128106595147973) (lf 3211543) (lf 918828887084204072)) (node (node (lf 55528894341157) (lf 828744804740546580) (lf 55528894341157) (lf 55528894341157)) (lf 53332287332425) (lf 3457383) (lf 864785692092792876)) (node (lf 12886352044) (lf 1876069) (lf 9150359763266782461976) (lf 864791189650931766)))) (node (node (node (node (lf 4630683653) (lf 8634058111277509328950) (lf 4630683653) (lf 4630683653)) (lf 101717107957911) (lf 1071983720075411622) (lf 8264979098121896673304)) (node (node (lf 29139004465171) (lf 8486511190180933402696) (lf 29139004465171) (lf 29139004465171)) (lf 9445602264933595545776) (lf 2105589) (lf 7379517370382741323804)) (node (node (lf 846763051944411276) (lf 134702523777060) (lf 846763051944411276) (lf 846763051944411276)) (lf 5436448837) (lf 3244331) (lf 1035927976698888232)) (node (node (lf 1333091880732508196) (lf 1044926384021225508) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 120410617757850) (lf 3539321) (lf 8634058105779951190060))) (node (node (node (lf 40134926082057) (lf 1035930175722389562) (lf 40134926082057) (lf 40134926082057)) (lf 136352328261784) (lf 1071986469458690250) (lf 8486421091800106762264)) (node (node (lf 12282175639) (lf 9150593979034708475980) (lf 12282175639) (lf 12282175639)) (lf 55531042086981) (lf 2105569) (lf 900805693018800156)) (node (node (lf 12953329821) (lf 134705745363024) (lf 12953329821) (lf 12953329821)) (lf 5436448841) (lf 3391803) (lf 1008918473160097832)) (node (node (lf 1417261) (lf 1044939578966261808) (lf 1417261) (lf 1417261)) (lf 1843297) (lf 1053965465221332999) (lf 105558753935412))) (node (node (node (lf 13758734477) (lf 8265060184905422045248) (lf 13758734477) (lf 13758734477)) (lf 12953559227) (lf 16040943847) (lf 9150620972045170425880)) (node (node (lf 101715094462601) (lf 1117021358502264916) (lf 101715094462601) (lf 101715094462601)) (lf 13490512067) (lf 3260681) (lf 8265123215508996046876)) (node (node (lf 12013887651) (lf 1044942874816839688) (lf 12013887651) (lf 12013887651)) (lf 5704933397) (lf 3457353) (lf 981879282806980652)) (node (lf 3288719399) (lf 7181475939) (lf 918817891967893528) (lf 128649974677556))) (node (node (node (lf 936845490254872712) (lf 9150620994035402981440) (lf 936845490254872712) (lf 936845490254872712)) (lf 106115691405495) (lf 134155586912434) (lf 8043555121041219354652)) (node (node (lf 119857237680274) (lf 1103469878763061256) (lf 119857237680274) (lf 119857237680274)) (lf 128106595147913) (lf 3277083) (lf 1053936877918584872)) (node (node (lf 94569074278532) (lf 6493992585651732906004) (lf 94569074278532) (lf 94569074278532)) (lf 48933972287513) (lf 3457387) (lf 8633941012189639344172)) (node (lf 3557187603) (lf 195719848296484) (lf 918817891967991832) (lf 900819986669961270))))))
set_option maxRecDepth 524288 in
private def p18321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e0a4834907ad2b56134811d15a70484045810495a310e415b83168a8711b4235839b073203bc18482450a8610ba53dc25f14f5181e3038ad10b9e029436b4ad18142029c32446078c0e1a5c05187da959f16542b783f8959b097c2554acb890a12324f6c4c713d92b261ef83f895430a0c5504ac786220cc255cc3e515712b1622c83e3085d2b0e134845300ca075a560c2c30596003a033c02b00cd2afe2ac8584957b0f94170841c957714cc1074ab98846100a4bcc26d096d0d161a283d892cb1304510410b92f625e40858964956f16545068a18956b084429b859f09212ace1328ab189060b5a557c48713b52ab62b18534955716542474aa983f602841084aa782d22a960fd857a954704ec11d4aa1898212e22a1c5670a852a7e1f2847e953b086c26ac4d5091d2a6e1ef83fa89ab13542cf4a9987760f5254bc13b05412a56298821082c305640c9415f82be058423f4a9384a203f2548c9d9091d0ff61ef83fc9487290c2184a8f88ca289e268859a8ae708dc4f44055944e015200fc01f0ae52a36225844095170ef40824a89812a0412543c4bf09692a161f7847e950707d4132845300be075a540c251050d29fe12881b494fb14cc2a84a7b84fe080c12a4a7980ca0482059c3dd07f502be26284aa800702cc00180ae94ef131411a89e885af114425542cf859e001c16b4a7589a211a2539c02b064a0abc1684a71825a0f52537c04b009e2942536c06501f2047a535c0f914d30c441cf4a67817e08a24f8c1b113e129961f3843e94c70c441cc4a61817e0dc252fc3eb001d29762ca849094b7120c5104a5987d60fa40074a5781f229561a8839a94a709842554a1f943e0a3a528c1f10395293e13684b8949b05041eb4a4b84da0a3a524c1b10881291e1de84b8948b07f4123405180a2013c5204a438b2e15f2520c3df08650a2e0f0828b04f128fe1f6843e947b0d441cc4a3b812203f251cc453066128de1c989d6946b0d441db839889e31124278410181fa040404b8398942b019408e45a787760f4a2d2c2b305a10a5e14b84aa8b4312fc1dd84b88643004417783210086289c02b4599889611122c8c4c1096d06ae0a780f3035605e2282c13700ae139428244f187ce1112273c4f109cd13f627e804c8b1b07f41214589942e05741214581841e15fe506854f051915e61e681368aef04b4073450380d2140a2b9c365015105560aa817e8ae313cc264456b855a0bdc169451f889612aa047c08f08fd0ace15982b108fd142e25e89e885b712fc1dd84b48357142c28f4045890e285201ac0350089010601a8040808700d4021418b8072062a02cc04b00b103ce02781aa809b013407940558096015201dc03b05b50b7601d82dc831b00e40c640b9806e02e202bc04b00ad14662cc85188ab316642b845278b4a149a285c5910a1513c62c884f080d3168403445578ab2155a29bc5590a6d14b62ac852c8a3b156428e45698ad615a22b3c5890afd15962c485768abf16242af45638b1215ca238c5a708e1152e2d38578869f152c1a7455b8a96156a287c5670a1d13362c084cc8ac316042b245098b021422238c58d08e10d3e2b1834e899b15841a74001899a0002265c4cb000113262648000893b120424e44058906101224bc481092d100e24184028817120c20544078906101a204c4830811126e240849a946712fc2554a21889e12aa2a4c5350a57162429544ff944213fa152c5670a910a7615284a3053913f62d084fc9463012c0e3801900a928be03781d8945b05c44ed4a2b85c20dca279c58109e513ae2c585590aae0a42034c4eb00d1163e2d2858f08e1148e2b385229453287c1484a2789ba139a0d4c04f035113e62d284f8944b07b41484a238aae124c2ac859e8a7f169429f4a218b02148250fc5970aa1182650f86090fbe028c34c4a1f943e028405286da943f193405385d0943b14d428dc5890a35286e0f9828c8b2f16642cb4a1983fa084229ec1fd0489135e14684d70a79285e0fe820e942b07f4507c2450a7a169c2c9848e941303c42d147638442030a2d1c1fd0b4514562c8851489bb164426e40b7806e02da2d1c20f02ba09122c3c5a70a7915ee1078531941e123a27cc531041d13962d184e489eb164427c41738b4213d20b7c16b02e605bc3b1455d81be0dca288c5a10a2114ee2d0855c8a07140c09b44ef8b4613ba0c2c5a50af506060c0800503091346268858689ab135429d415d941214f20adc15b02ba11fa4fdc26713f5284e2408425092d284602e8332940b281429e4a0f8b2a28362d28530899f165c26785510519126624084c5046212622a6c9eb001d135e26b854c94170ea43c945398b4e14e2504c5a70a5d281e0fd82108f3b0e843ce44fb812a11fa269c4d309f528162d385929407050c1ec4a0184ae09644ffc209036d14ce2cc853293fb05840db49fb827e017408e49f988e6277a195c44b06220caa4fbc00300160b420aac15502a6096a4fac2b5062927ce15a831893e3098412d49ef898227b613284aa8823104423f49eb82aa055c23f449d898a12724f4c48109310f461e884aa93cf131c25549e588a611d44f1c2690955278623a89df84ce12aa4eec1590369276e24783fb13b316542b7c5a50add275e04b80fe93ab121c24849d383e211a24e8c20104de090a4e7c1f10391) (ReplayFast.packedGroup 6 0x3e4608844f1826100c20583eb02fd304e07c8c11089e2bec0bf800d17c301745f04b3d889e018c59e4c11889e001c03182cd17c1303e4738bfe86ff0dec1bf88a29803124c2ca8a0d175a07ec600820e981707bc0e44c0398060e0c6054c0d904e0ddc4024c0b8e6a05a43c04c0983f6121c10c4c0787461f8a602c47b07d62ed2473c3a90746239a5fecbfd10c9300e3a181690f2130065d581690e820e843a14be984c6095c1048be897ff2fd44694b1583da0a323e7cb150f9e1fac1bb87e0962b2ffc58a83830f912ffe3e6837d0fb12ff61c1885297f720441be880297f30ea41d1886e8c73196c31c83770c9d19d61428b2d0cea2fde5f3825497eb0e844654a75891a29d42cd4bf380f62842587c00d000e0fa45874bf187c611642184bef8682118a5f6c06f05452fae5f3825697d3098c5f3800f01ea2ed25f3c2090416003a5f2c28105412f8e08d806d023d2f8618c833094030a045004bb784060a145db822c97bf128425b4bdd88fa0a141144bdb890608241f5847e97b304fc1514bd782d2083a5afc44f16bd2f56241844f15c12f4e46183a511552f265e488d097a3080c1428256979f080c1428254903f2e1440f4bcb82d22e125e3cbcb178d2f3622b846497970ea45e4c3ad0db52f1e46883b10dd12f165e188c987520e844644bc3974e23425e0c4bd096913e64ed859508de13e25dfc46d12912bde57b8492977b05dc0b886fc97770fc423f4bb982ee05c43804bb78cea09525d9c47917652ed60db825a9767063c20f4bb193b212325d7c1690e990ff65c983fc975b203c1d0881097571e3c1d0879097532ea41d083a70da92ea646183ad0da5133e267848e95232a445644b8f83d62e3a37ac17702e21bd25d2c3b117492e9e1d183a911c92e961d183a90dbd29760fd858f14b92e8e0b689da97430e8c1d487e2973f0e8c1d783a911692e760b487449737080c53d827f046219d411346a787521a9a125cb1d049612e2525c12d14952e661ee848513b52e5e0fd848908e12e561bc87e694bf102c20282cd14bd2e4e556821497230d441b74af195e22752248c4910b2a15bc50683fd06ce08525b3c05d023a2d9c08f4b8f825a0a425c6c2e106dd2e2e099812f0c092e26242848e970f05dc5c2c1fb041d2e0e23a84aa9703097c101827f04ad1b363668b810d920eac36a4b81875a0ecc45546cd875e0ea41d886cc96ff07ac0ea4b7d86760f4a5bdc28509712a161018a84856b0ad418b4af183f62bc25bcc133025e19524a0c9410d7115f613280ae8ab315f42ac8ac8968309bc5a04b77897a12e25bacafb08152dce29f80ef14892c5e0058b1696e30e844324b6f858e2bca5b6c0a504212dae57981eb0676289a5b4c1eb052128a6514849096cf04e40584b65850a12ea5b1c33b08c52d861f2841e92f3115c4bc4b5f858e2ae25aec09101fd2d6e578849296b316542494b57856e0c624e5c42113952d561ef8b2a9447288c1484af795ee16525a9ca7d05212d461ef8a2c969f001c0c14b4d85c22c7a5a5c1f503b502be24080ae82bb29140ae8a169693109420d4b47858e1022018c03106652d1629b821096872c0c4ea4b41943e275259fc2cd02fa102259ec2cd06652cee05280a70b992ce61bb83790d8d22961bb8379114925060988628923704d42e14919812a003a1e2c3c507820f3448d43c592320f144a04b1586ee0de43e74add870e2b724e6c35114c10bc62268b1480b3020c4e6401980320162175c2eb05e12ca625f8a9894db098c5364a6589822ca24fec44914c910ee21d89fc966f12f425b4b3581f20e72599c39b08fa096a0e6c17703992cc60a183d6965f108424b4b2d8406089a595c17107f52ca614184b6964f25e41464b2582da02ca591c31509e12c861f384490809289e2348a27092506360a8818c963f0d441de836e963b0ef452a4b1b897e12e2365c3a307620ebc3654b198c8a0e9c2e4405580220152341cabf08c90e4e04b83928ceb05640db405580aa0102338c44b07e60c3c21f46618cc219c433a81710d0519c60b4816d0d2d1986330867102ee198a58bc00701612c560d881d4962704ec13384c105412b3e24283dd159e123a580c3dd1602123a282c0170a092c462678492961f05fc2044b0d897e0f622d3c4bf0b4d2c2e09280b7810202da584c1f10521273600b810d01511416087850489cf005c2734059838e01624e5c3e508050a662cd8492852f0a6414b418b829a062a4e3c1a713a1258613180fe85e3271c17889cc85d70bac17689ca92bf2ab41ff42e992c20ba44af45318a62281a583c0f90406095a582c2e708552c0e2ca8a0d140d2c06238859295ff0f942024afd88f20dca4abc95712a52bee215842915f30f9420443f987ba0fe257bca0d0429139e08784e695eb0c4421f4af388a601941994af189f2165255bcab70925139e02b84e701512bbe1318aee893b08c424e458183f616024c4c1f3052125ee0b8897781662526556820e819b031c4a440c9819203340688976819325ec064898892af065c4ab4a7984d229e2577c0f902352bb625e849695d7066c0cc89a28517049c1454ae984c2095a573c32515cb0abc18a439387260412545c28115152b8e0ad819095c3098c25542b786a60adc23f4adf855e00bc007418d83c6063256ec13515b7287c2494ad9850e)) (q (ReplayFast.packedGroup 6 0x25364a8894d15d626725d5c169033d2e9e1c1882e92ab05a450b421f843e0dca3c3c78506f21e0231cc2050c710dde3c387a706ee1e62072c0bd01c925464a889548c73081c00746318c7218c41c388888c730e041bc863486ff0dfc31c8c1f11a52e8e05f80e692a306740cb895097430d54103847e96db0194197405592b201544b94b6788fa089a4d7cc0d103121664d7885910da0ddc43d49af97fa0df41bc885692ab26bc575895496b300bc058408f811a023a5abc09708fd2cce23f809306e52b560a0805b15a92bb61ac839a957f09bc2c0430584d20f9c22681b108820c1407c8b3309660962182c48307ce11340d88441088a2afc18a82af080627d4134845f00b6075c03a807d095612f41824abf87ce11340d8844504d2019459f8ac3061e07640bd8079001e03d408e4305860a10a254cc4c702862a62439c3df02ee21cc4ed4aad86c22a424afcaad00fd1e7e4af820e8f1b1e341d2879e886706941848432955f1eb40bb87ee955b12fc1a48a5d82820f6252bc3df085d20261d788089407115c16d4a01827a2ca2473c4c30776239a4ffc2810b4127ce1db8a5693d3131c501468382da1a0a4a4c07f077612fc473c14107a923265df83fa918b0f7c5d1460385320fea2acc3a90e810ff60f889d307960a420aac5270a9d01fe03f81550c0601fc0aa817f07690c9e47783a911b101fe2ac817f064e01fc1d1879a80ff156403f817f174e2e840bb83fd10e711b4275455980fe0c9c468879107be15643ec864502ee2abc4084559864e23443c8807f04c621943ec81770ab220445e781a510e308244e7407f82fe0c9c03f88e711a50c9e1d483268533158c14c432782fe098c19388708c8b0a042608263140203d453d8c03036e001409f80b117da0482193cbab0742305446481770ab2203c6018645070e0c9c5ac455987be2aba24bc559092d1de63bc849290e305fc03f8bf48923121c52e43fd89220d841b183fc8f8306940e4479d891a1de64ec8a9a88770e8c470407f80fe055421d860382fe23841d188cc887701fc21d817f178510ee03f817f090210ec301876b8f360e8c3c846038ed60e8c3ec860310211dae3f1860310351a0e0f9868315351d7e2ba856f0aae160c1468c1b08c91bee39f83a50e9515a61d488d68aab07ec5b6455382ee07b40e4452d87522eaa24bc3df0861119e0b8881e8413082454d43cf846627a2104c52d0ae901fe0aa826300fe280414080f9166e115c1048c15076a0b7c1a184630b060ea45d583278ade05dc54d88c885bf0ea41d0888684130a0459b84bd092e1094230407f82aa120421d8c2100fe082416f8c15064e0ed61d483a111890c9e19383b507421dac3cf881f02e21bea1dac17703e20ea41d0888706861f04234432787520e8443142df897a1204570826301f22d9c23e839f064e04e408e420980fe3084240843b02aa08243af82df0ef21e740f883a1112a194c1a18385026a0a442a9855509a215a423383b5079d1de61d083a90ef22eaa40fcb85155a2a6a3bcc17703e21de41a189d30f83160c2b78a0d1536207a3bcc633184604d45a942df897a1204570826301f22d9c23e81f913fe0e7c12c832704da047408f812d01360b7c147475f8412120421d815502fe1d7c1d088708ebf0e8443987f90ef2180e0fd857382ee13ae4a48a9a841301fc0bf820907421f2c301875f068604d40f8848989d611a2194cabf08d108261d087c080ff30842b981f700fe2bb425e89e904c6082216fca7d0421093e1d487de80ff2bb421280f9097a12045708461166e093c5ab82df068e0ca4180813900fd103e1f1848908b2062420742df868e3092104c17f176a2d9c23e820904160dcc17d82df05ee27cc1968063001d2ed606c80dd02352d9e1318bb5000a00245b34c2580ba0cb2611c801170e1e0a610c481097a05541318455095515ce25e8481087615ca013c11b023a009c0584c1f870a22421dac457076a2f0260ec1f3144d306e22b826d166d30660f78464982f0d4c23f4be997d230561d483a10fad304e0f88464976f07cc4dd4b9f8596101a0aac155097a304a21dc4bd04c6080c1428bb7179e2dec59b843b173d304e5ea817f161d22fe1d483ab0fa11f4e3ec83af0fa522ce45f83a91165301e1a8847e91670eac45948bf91a60ebc45f415582fe05525ffc3e517fd301622b84b4980702fc5db4c0187ca101a5ffc2e108312fa660387d897c309fc5964bd3800a00341684b9f86d611fa0aac155161f2e7c5e983ab074222a254fc483153d15ee44083ab111105560aa817f877a295a0aac44f02aa0b1c5878be082ab05fc58e857b174215ec0bf8155163a239a0aac57b02fe2c74608826317a2113c5ea84c102aa0b145f4826d17fe30041bc837d17f6215c3c2848703e2133a0aacc0502aa10222bdc17f163a098c5e8857a86ff0dfc31c4a4386f20df41c086348ceb290c247417f84c62f5426080f9182205fc16286750af6239c07c826317aa1304608817f058a19d42bd80f91742098c5ea84c101f230440bf82c50cea2ffc600837906fa0e8c4494c018926165450683a307521d2c5eb879a97ff07ec53ac3a30752206a2bdcbd509822ffc2bd87cf0f7e1c243ec87c90f660d0c0f9848714e915ee6098c01180615ec2438bac982707ec5d64675976e19d405f823e82ff) (ReplayFast.packedGroup 6 0x28c34d48ef9112029c36143c5878a245c1e183cd127904ae2728056816f04ac05b4871926a0bdc495467580f2076a32ec487143d196e46c88a511dd18d61be86348c972274452888a8c6b0e0c466461f919e0e1c32545f18c1605dc32e458989021f8432780a10db915fe1bc83810cad157e36e80a50d3512a6253813900de04820a3c49f0696051c1ec442183fa069c123441b8836107c170842a87df11341f68440869b0f8c22c867485eb28745d542498502097c2608c27175108de1f6821988be11020cdc26f13a20a340d28b7e82b7056c22f8659043218540cd86550bc6119c302415b85ea12f410c819b0caa178c124815b096e12d41a685f103de0fbc140823687df178c2f8816d0c3e0fbc32c82098412251a1f7c48107da258c2208369185d0d3610c8249046e0bd4240815b13dd0bd610c823b049108660cd86550bc60bd430285e304920d3432c845f14ca189c11f81f3166e09b42bf8218869b066c32a824907be2a6c2b685750a9614dc50b861f050a0d345e781a50862115c59b8a65047d0d36124826104be17c4313823f057707c43af424982b6066c32a82bb0cb6120425e85e30c0a05c425582490cb22a6c2ba853708ce185432a85e30c0a05c450b861f04c22e6c2f8818103ee189c0f889a284330a1410c42498576196c25e848102b612ac0cd86550bc618140b883ed08be110459b81a504da092430f81fd0b110c2e0d38870859f056420f42bf82da2a6a15dc6050336195421084f882b7066c32a815b08a617c422586590c0a15cc0ad8453089612a425284a103fa07ec30f861500fe2dec5e88bcf146e057c0db422592f20a32111c17709f1056e250819b0caa18f432382bf02b618d41a682cf067e272415d86590446089420984b48577178c32a844d0be205b40c082ba82b7246425284a105c2089432c83ed08be056c25b42259232066c32a863d0c8e0afc25284a1159215b42a58223096a12e41ba830b00160fbc60b82250185088e1de855e82b70b8423f841f02b6088a185c42d0c7a066c32a845714ae0c5c1858651077a0e6248cc64706a2157e1d18650884305c42f142238446064215dc63d0c6a0d3415d833f13550bd60b88604855705c427c419b8556066c1f2844f0806191c57f82cd058a120c1d1865106a22c7423f89eb12310aae155863c85b3117c53242ab875e191a10cca170c3d07e6228840483a312f4597419b8906108c21085e30cb630d461b84210cb6108c59a84930b36134431a819b0c7a0cfc234419b8336108432d85e3084630d40e884c113c217341d8864683a3189c0cd84210cb6178c1f28423186a2cd4249859f0aae16545068605047e0a34136864705ea26ec0fe81fb03ee187c30a8b3f165a09845e78bdd031e074415582c515f5066e210865b0bc60f942118c35166a124c2cf85570b2a2834241847f03f2066c31e821905b2189c302864705eb2f5c14885f1042204b404d8a7916750b664f785f117ae181210cc483186d066e1f2848308fe07e4210865b0bc6108c59a84930b2614e42cd84d10abe18d419f8a27183a118c31384570982299425b861504da121c571821916c2066c16c82f4986f07bc0f985f113de189a61ac63508a2113c2f8863d03de0cfc5138b359486191a194c32907fd267e1888b3492af117c20d494f933e255c4a7499f933e066c0cc89a4933f267c0ce89b0931712a408e4711817e0dca086c98b021a1c424dec3b30031102e227840a9317043c38844d793a209bc26b4969935226f40cb89b492cf0f4c03d83d48e2325a40848966821b04344c547018eaa1c440bb87008fdb05a40b687ec985b00546164c3382b6064a618c267023904061288100985f057c0da4c2d833a0102614c4df0ac20e2a2adc201048913a62ad84e891930f94210840482b305640c84039889230a201bc03700720872075c0bf01d513e627c846b119113e627c848e8163023c0584bc397860dd25f5c4b5077a0c522f7cbeb0be20de42f7437b8f321e9c1bd85f697d70e1c1c08790947b112c057429d845e04ec14e4339877a28f2155cbeb0122003a01dc339055600ea614c3e7088114f62a7853f0a7930860538a0697cb08041378218949311345244b0b818e2c2a5d4c4c117c928e60328a389663131c5984ba5974a2ea259fc453167d0bc613082f0958f112c5634b5388a23082261c4c3079d2c365a98a18901b30a44068b0c984b12fc612480d985a0d244064c2d875e205a615c02f05a130a61dd84bf00f60f4a50fca1f091d309e03c829e984b0ee41eb4be584be2f92611c1bd03b12d2e02d8b4a92c711044ee841e90bb0bac4b140cd819a21741d78862935f102c20283e905a122161338143024115ee2bd83a9075e2212402c805135d30861f5817b0809307e07b80ab023d2bae103810492972bac00740f5801e03d45f5405592b2269c02a819913651c1e1d5870691570e1c4554947834e0722066c3a3074a216a064c0c9129603344a34a7d82d229f260ac3af0e0d30360e0828c9807128c0904bfd8eee0ea43bd4bfb8756216a5fac639180d2bb607b8aec97db2e0411d4bc38122030a5dfc2af001d2e9e5d3883306fa20ea5d3c379174d187630f83790c3920165fd8383100929f658a8a7d142d2bae1ac80f7062e0e7a402c7ff10060de4402499d8a9610c24a8c1351449))) (q (q (ReplayFast.packedGroup 6 0xf4c23684d108050c763f18487103611b4201846b0ace1344218842f08c6069453d8845034e1e6c541831d1169100e2cd85350422124c1b188c287a711940f9874a819b12fc24383d307761684066880f0ff227fc56c8808819b0eec25f8aa110c6033452683b10d6903361a480cc87c7258412a43d388ae169c19d84630b16155c2d08a4b16510f161d886c08283121422f88e3077612fc46383c507620f5c0a086e0878b12141a483af116d07062bf861e829b05344b8896b038225ba1e1c20315d50f0631d863d06f2190a1c5c45108110dfe22681b108890dee1888598836f01c419581b6813f027c1d883ad11a50dce225845300fd07162298b6c821f11641f1810e8387099c151414d829a26e40e289a4829b071c0e189a0806b2a4c1818a7e802b06640a68015006a05e428784e086db0f9c2044365837a2ba40db4335840a2ecc5dd415f82be06f2181c26900b6048217fc37f0c62290c1c483830c8d0bf62e485cd06f2174a086c381070e2332085c10d02150bee2f7837a85f313cc28642f382e21d42178c9a9136a06644ad42dd8f6a1db40bb8820852b0b7414a42ed87520eb433542dd85ba04d4098866685bb1cbc097866e852b178c2ee81330b8103f604a80fc84431c1437a8730843b1e041d88678841f11f41cf41d793aa28144e84173850616820a3c45313c5043e4a381a7133a1492074c45113d9039e2278a5e81c7113c20140df95922a442ba846d1689037606e86ad07521aa206ec3ad076220ea005c00b06ae036e07e839e81a71a2c5958666817321941d686b2816f2ec4564409f8dba0ea43754081875a0ea436b407384d2258a02cc059074e0e8c35440598d560ec441c40438362098451782f080770ef425a402383fe027c108401780e6026c23a803b0046005c074893505fe0dca00bc017004600ec241848108ea16241b94017802e01cc0718059007603142408903121a004c0214023802e01cc06980e30046240c0098073002e00ec24080d300b2031448680438102010c26c8173016e02e449b8217052a08e202cc01700e60b9c06980e300b2240c179807b127d034e2418481085624d201dc01700e604e401d405989061204582403b802e01cc06e80db1202004c49a8917018a120c240806d00f6241c49882f30086136426d84df0a7613bc2b0803b06ca034c438892d066a0b7420684268077005c03980dd01b6240417980c500b20e2c48783c116ba24cc1ca836d125e00ec49640d5890e2a92065c70b0fca05b43b040b5977a2ebc3d0401786c6005a03bc46f041d005e039809b002e039c0768483094e120423a80770196035405a80df017e08e438c8813017a0dbc0b8810f04da2c7c5458281101e2ed43f88a090d45043e38c8483102605c40a340df817e1eca05ac0730136005c07680e700ee035405a8481042e08e406f87e1090e123c2c9853903ae127c25382a309061f6c38481f511fa043a0ebc4810fc2121c136821b04020a043dc40df80e6026c00b80e701da01dc06580d501be11d41b784810e92120c46c8171017a085c11c84a7028e09b458f8a8b0502232c5da884314121b720a3c4a7093e0a8c087c48303ea01f40c08923079a244206fc1fb00e6026c00b80e7042e1204076823900ee032c06a80b5090e123c2cd859309a214e410e821b04da127c25382a303d6061c23980df021e2f3420f410f8906120421340df8792247206ac0b50906129c24f848111a623343ec80bf047220440fd848709aa086c13682a303ea088c3c840cb80ee01cc04d801701ce02d424f8481019602fc06a88d30fb2204424381fb09aa293c10d40d5890612041e280df01aa247206fc3c5090612041e1894501ab0bec21540cb80e6026c00b836d01cd01de039809b002e039c24f83d5077e120c240836d00ee10ac00b8073018a240c49d801305da30a40214077828e01ca00bc073018a127c23a801706ca032c06a89351272037c03b890d07b224fc585812509ea141c2bc810701a60be41b940d580e6005c1b2847500460bfc180855d1255034e24087cf014e2ce4375837d11dd032e24184751226247448a80df004a15ac1b9401780e6120c2408475002e244c48e80df06e60bfc21540178196005c47d8073079a034c06f893512620c0c01140d391f60f3423a837301a6008c03b893e81a70bfc17e893e8047120c240842a802f01cc06280d30046247c06f890b01022c2c27b84ef00d6241400b810f0151008e241802281a7120c48880238302008c0c18153094e129403a806b03ad032e24f807707b101ce253849f090224f406580d301aa01cc489890911fe08fc11d822100ea0a8a039c07307a523f60b6875c91f7120c466874302e21f621e9c93d01aa1204480823f027e0f4a34dc0f917011626170842687a724f406a8903019623ec480858907020e241c3849f08ea1a6c1b788fd01421f641e987c891fb127c36a86bf07a70bec1e9469b890208fc34d86910fb20edc3eb8b5d17da23f407887b88d37028448b86d48b130354069809b0b121a6c09f84a712f2048234dc481047e244c03989008b131a6c2c4497980d623fa49ec93d09020d8c327493d927a0d8c300493d927a0d8c15585e092c707d45ec493d89060d8c324491982860f521a7c1b114f50006154834f0001245e2d3807b16511a6e2408381014a) (ReplayFast.packedGroup 6 0x229444e42df834a0572013c027122e0b7c444420b84ce28f2013c4c3004e29dc2be820b095e23f41d187cb0f0618cc0fe80a502ee084c29a85630a5602cc44b873716aa2cac605889907b60694443c44b0431187e3e6873908ce22822bec4c3004e082c286c4530af9130e01384bd0902082c2618887105e222c42987c903fa0e9c35f81470f0205dc50b853502ee25dc44684eb111e112c22f89088987009c10584af121a0e8c44a88550f961e0c0fe817703e2130c55f880089870ea44498177098618cc05285730a1a187c44c490f88961ada486c481097a051c1e2c3a30789009e013890b920a222a484c52b0ac6273c1fd81a507b61102482c89106b71f241558734804f0d6c25783a3112a226c44c83a9004e1f2c0fe8a9106ce2a5247fc45300ca07621adc8fd095e0e8c44d835b0c3f225c22f83a911fd0d6e1ad861e91ff0b6c449435b86ba0d6c1fc89d91595187e3e581fd0c3d23f61d1889491f70eec440c4bf150e115c5b18a4c90632a2423f44af874620c2105c20b11060e8c440420b874a0ebc44340bd84c212ba04cc20b017a0262477c1f30ebd0406188837b02020e72472c12d15dd10e61dc8479073210e447046c58d1a05dc36248e187722a1a46cc45f0969234e1418b1287ab0ee425f83d4919711342554371877a0dc245bc3ed08be110425084b4916b0f7456585950ade13a41ae83f8915707ec04d8a9490df1304255484f81422a5240dc459182520261318b068ff309bc60689d08fd3121422c85768d8307ec36047e384d2019422981da8fbf12fc25b47c784de0a3a3cfc4870aed1e6e0528a18895f11340d889f104b211dc23d84ab095e292238fc47f04a630ba1f1c485090e1c7a1e1cc2f08890d660b08b2c8197025c5f140b5816a032a1a6c72106ed03ee0458395078603ec082425d88fe078e1ac8357001d0546242834c81e705440f180f281f70f8c12e409981f60d6404c42558502097c12a472186fa0de43c240418dfa0ea437c401380260344020470f8e361c841bc87188dd7130414081c28dc30cec61246df87722c6a29ec0ef0a790ab659082c70851087e156821e8d83121c54a46b788be28fa35ac42315fd1abe2148b208a7b14f414746938d261abc1348ba48ccb1c641d886648d27128c1dd89668ba7174c2e1460b8c160ec41d388628c9f1a4c1d186908c171ad41d186b28ba70ec4300455f8ba6157c05180a10fc1174e32785d3014e182a2adc26f0ab51abe134826101f91ab61d883a90d291aae34883ad0fb108ae23d822a8d5307f42754699875a234233cc747076219ca331c66307621c2205cc0b907620ea435b4651870222aa20bc19304590dd637283b1119903f61a884a709460ef401d8b1d01fa0e6451d8439082e0dd22c4c589049d07761db81dc8b131abc053884083570d441de81aa882f105c23041dd86a206ae52a8a3b06e1040e0ee81aa81fb0d4458e80fd08fd025604a8102888f0fb422340c38a0e1622048c2070121022604480c280170c34005464384ce2f6231ec267169518ee26389188c630fb44ab40f584c603d230fc485160117be1028bba8b9b131c56b454d805a15322aec3950631093e2ae824f0fd1169e13684570975165e0f5833b08d1162603f845315c115fe5c684608af3054c0de43f58a56073a0c7c26707e9058e0c781628abb0eec2ae4577951e123a2aec4bf0aba1f1c48c869907621f7a2aeca7116fa1574244456b88a6294a2b0c12d03d628a22aec1f30e1d15460bb89768663113c18682c5066114ee28984e5137a28c2296c311094211142218479095a0e62223c45f147e111c22689dc8a1f0a0422f8b368a1b2e4c059422b986608aa283c44b15c113de1d6867c89eb09fc1018a6689e70eac3c444ef877e14b21b6c44906d913a6100858e89c30ef44e644df877a0d4453142c188ae164200dc01b058213a402b44db82ee15bc506807780ee0fea26ac37b08f229a2252c395065d04de42183a9109d0496092813688d7028405286b288c707f43cf41d389062cfc5fa41b787ce0dec227836d158e054c0e981b6885f10540ca44198982309c150440d805e2c5c1694403898e2b321fac22f152d0f4e14384b8818703640614369834e2fc21a9c44d0af90cd62228ae703b10c762258af4845300340da421187ea0dea066c44d036209840ec4091970229ec13f809102c208b2023c3e508462e7a013c31d0fc6011c18e80cd090e206c532874b090a238c1e984bb091608fc013822906d62a7c2014027863a0334243881b14ca21bc023865107a61d2c0f984b70946080c10383c3108a084436f8be301362c340968026842304bc0508b0c808f0c74066848710362994437848511c60f4c3a581f3096e128c236846b081a124c2ca859f0ade28342ab80470fc62cac108829111c2026c0968a9f0786046c36f80a71185011e18e80cd090e206c532886f0e96121447183d3081a124c2cf85570b2a283405f81f3097612dc24f846d06aa0d4c1b48335001e1f8c02382110522026c2bb440d890e0c7440d80bf019a1d2c24288e311860df444982e115fa106421187e308070aac47043d3863a1d2c18e87e3063a230c0668487103629944378285108a09b40f9828d0a9e1544506859714320d8c249431d819a0b6a0a0c12f15b503360a080cd11ca115c3f1831d10de)) (q (ReplayFast.packedGroup 6 0x10ce0ea843314711c863d88b6b0fc51b9613787748b9f1ae42e781350dc9188e48d86948713093c5a1880c87071e1c39083830f210df61c4838106fa188a1c4c6250712214a16ac02f05a911c61598c2a86bb0f7c548835d08e11a9640783b107461a92407c80f074e1a8a112c59f0aae166c26881f1044a304a42bc8130752208242aca0b0f41211641c83a1107520ce53a8bac905f0ed44664825828622140458c30819711fc04780ca903b205c3d9876908421fc2408c655075a173a3cfc3a90fca1e7c32a474d87521d3239dc6490762173a383c7070e151ac6358874307561cea3eec7e707521f7235fca3708fd184635f8379070e18423e8c3a711511b9e3da83790f651b6636c83a907621b9a36cc8cf075a1b62347c7d10d220ebc34747d187620ecc3e846d190221b6c1d786d090230ec41d988b08f0b2d4c0c88abc8daf1e1440946c390ea0ea443343d3877a0f4a337c66f0d851afe30a8381102117be2f786bf117118ae43483810c551b0e36186d6900f2e543ee46c590460de440a410d821a1b12400c8bf0fa51a9e353880b075e2042367c8250752205a353c3ab0752201a350c6a710220eb4351466f87620ebc367437586ea201c1d986a286eb0ec41d786a0810302041ba42ed8cde0bb43a145cd8906113c51943bb87761732337c3b1075219ba353c3b10d4d1ffe0d381d68f3f121c0fd80a507022ad23c2c3a310391e0e3e183ab0f791dae1348ab089df13bc3b5402d858a038a014c029005a0482356c13902411aae35686aa8f03003c52c8c168ef30ce4568803a8e7f120c60383eb12951ce626389de8c6728d415a86328d8f1b1c45d83af119d19a6334873b076619aa334c3b1075e19a239bcc07161d1cd64ac898501a22652369c3a10752231a363c3a9075622ba346c68d10111b1632a83790c911b0e1d988ac8d7f0ebc46646bd84ce0482358c3a9075e1cfa08dc13f02351a7e1d183a910890d2e1d983a50da505261a581488d1b292c5774683845e234a319c3b71721187e14288088bdf0eac1d488ac8b4f200c1d487fe8b23169c2c886be8b2f0d4453445918b4e0eb4444457d898e050c0e1456b814e2a522b0c3b70c75150e09a8b408a1f069c12744e988c212da261c4bf0772259a257c45f0975126e0fe8572881b041461843d98b2e2bca1ebcb85140e05941e6c09b06990f16188890e869b29e45c787e2869307ac3f142498ef2093a11ac1fd12ed075613488fe808b28bc0ea4027869a01140138249046208d444587c90e6a1ffc0b881fb12ee119c446850f111d08d61a485a7004e01141a68249046a0d241ec857a869b242c01380450502097c260834907ae12bc17f85910492115c11787cf0856051415181eb00fa07d41a6818102ee263c4d683cd078a228a1ebc349004e01141eb85a70982030c215894287b30a0412f84c106e604fc321807d00ba2844206812087af0d242bd43c58f3e200a1a4c02713fe01120a4c14907b1087603e84c2808b011448b88890a86009c485848109d101160228561008a0d24473849a808b0f5c2d383d7069212f42408027008a15ac1d883c5043a1a341dc86c503e22ddc5bd826d0b021a7a286c12f05210f5e1a483d70902009c274c4bd018615ea1ebc8e706930f5c2d383d70692126e1d886b08693126c2d0826d07760f5c27484bf004e2dec1d883490d3d126e02283d7804e05fc1eb83a30752224a1ebc02702fe12fc1dd85a116f609b41d1849b10aa226c400834986920f5c096865c8a0f2c244e9812d0dc1130e25f8a5c896b15ac283895e89370e8c1d78882808b0ec41d786bc804f130c01380451066126c44584b50afa22242a1850d0f02082c44781a70f9207f40bb8abb0a52302c39a44b58936222c41980450986009c48b8889096a150e1d686be896b214c25e8481028e1e040f884df111e1f240bb82088937009c0d58833008a150c1058267004e15f41d4889d096a106424d8283097a17ba25ac231096917be1a883bd14ee00ec58e846108262f0a2a1c9170a86169e1d883a90d85150e48b85430ac30ea442b4543804e011441989170e6e12f4240814707521e1426f803b1142115c3418738896b187c4014045804e20cc02284b511220ea445144b5912212d4274c3b10d8d12d625f83b90c650d6e14682e3834a07ac56140458f06130c013891705c60ef4260835b105e2c7425c80ef04da01143e7435b954213041ad83a91006121c45a848d113e165446c88a107be02dc1ae84e885c7245c01384c3096a0ef417144b590b220bc58e8201090e09bc0778a0e85c7245c013883309861e0c25a84a10946127c2d388531112150c3ff83ad0d7e2bb42b0846d090a22341a8836f0bde0b8c00780630f922adc5ad8177013605943c086758cea300a2b0c7c903fa2adc5ad8177013605943c08a790ac21f8a2d3c9170752215c249859f0aae166c268889508ca169c14644b5896a0bfc27083d2896b12d448245438402275413783ad0b2a166c2cf8adb0d7e14fc26885570796090c14689d3034a07ac5618780896b225c24284b50972115c13683a9113e23641a885431141225e24683a90b36215c26884b508ae119444ac1f30e7120ce48b857a905f0bfc27088048f970ef455047839116245c39bc3a9113918ce1a48a4c8afb0ee42e644c3905e245c1d48832895f) (ReplayFast.packedGroup 6 0x200a13ac71b07521c620f2c111007e09dc21981e50f6e09d44094433892616542b784330f6a1edc1ef860315920eac0b282b90e4110ce249859f0aae028c41082e3826a262213bc4930b3613442ca856f0e3a0f7c3018ac902ca0ae41ec8717075e1c6213ac5f30dae27cc3fa41e5892616540c2856f07be028c3018ac90f66059415c83af05c5044601f81110ffa11442418269146600fc0adc7fb07521fda088c7150f5e028e1ef81710c0500fe051803f02b6121c246859f0aae164c29c859b09a2165450681e5075a04442ff87050bad044630285e3140e04444c441e58b8616ac2e085a9131206840f98c1d079609dc13a85cf08c9056e2e383b10c49028e051803f03ca121c246859b09a21654219815a871f108c4e241e5891608f40a58487091a1654001815b03e60e3c39a415b941a1c0c33140a3807e121c2468595141a028c554877c81471acc2aa868a807f028c245823d007e07940ad81f7176e041c243848d0b3e155c2cd84d10b5e176c2d685d500fe2c240f88c13077e0a3422e845b068309dc281415b8906121c246859f0aae166c2b28595141a09a422884c9081e3074519815b06762dbc0a084cc82b7150c0ad8341068617f41eb862e8a87195c1a18636899b195c1a0863e899311441348483090e12342cf85570b2a283451985e30756177c1eb85d683cb00fc243848d0b2a28342ee81e50bda2f2c2fd41e58146120c1348451146600fc31383a90c4906862438b85099e065c604403f807e121c246859b09a223ea01fc1e50992028c01f807f03ee122c11e8bb70a8500fe2458487091a166c26885650a3608f426681f3081e307423284570ba617a41d487cd007e06843b981a28bd31f641a187c88ba70cec5b787870fce0d043ea44cd8e160ea438444c983ca121c2468595141a13343df42958e5e0ea439641e58146121c246859f0aae165429f8a0d052a15540f2807f0de22f2c4c481350f210796503809b170a0594134845107ae066c3588b0f183a262447281e4852b121c2468595141a0a54266877708d72f2c3964295890e12342ca8a0d0aaa281c5c288650756026c0b2885b044329e40d4c0790fc50506211878481a7120c13484511465028e0d480a30e76121c246859f0aae165450684c90bd2181c0f98a070a1a1a5a051c1a9090e12342ca8a0d0ade2a6c051872b0ba5028e0d481410146121c2468595141a15bc54d872b0b36134433181f308ca115c25f8487091a167c2ab8b268147121c24685950ade2a6c0d48a0d08d60f7c245823d01a6000c3df80a3130906a60a08487091a166c26881a90442192414a83a30ca508860d482210282121c246859f0aae166c2688595141a17a42ffc1f308ca115c25f8b268bd31d142aa870c8bcb11742e7c45b0a0506a611081410352121c24684cb8b361344219c1f3140611920d4c221090e12342ca853f141a06a43e289490de106a6243848d0b2a06142b78ac91536164c29c853f141a06a439842218442132214ac3b911010886243848d0b2a15bc56482b9153605941ef8185141a0884219862102e21ef41d787be8283122c11e8141052a132c40882ab0b860eb430244cb891608f40a0814b099617942e789948bcb122c11e829502960aac31189948997121c2468595141a15bc35c866707be034c1d6878283cb20d41a0883a828318a40a08487091a167c2ab8595030a07942f288c50556132c2f445e58caa30741e5898889970aac05b8605075617fa0f2c5e50bae132c2f041418c52121c24685950ade214c3cf81e5153605041d480b48f3f121c246859f0aae07cc14881350fa61e7c46647d3891a16540c282ab016e1f4a429c629090e12342ca853f141a1ac43e2807f0de11f16243848d0b3e155c2ca8185141a0f5c05b870c8c53121c24685950ade283411081850c52132626488668f0721d45aa87c28c5302dc314477d87621efa382ca0d0e06170461085e08e072aa42aa866a852b052c14a89948ccf17743828aa90ccd1bc62ed86f10aaa1be44e387228de31bc44e387028bb7176c3ff85d48a871c0c2eb85430e151dce0cc819712b20e3e03a89ba83cb121c246859f0aae165429f807f071e07943b9872712a221223adcaf3177e0712398cc150e111cae0b884cb0bc22aa433546f5890e12342ca856f15362b240c285930a7214fc50681a9970e132c0d4446b82e2281c23585dc8c530f7c2438621145a1e0a310c72d075e1caa110c2210e621df45e587c484432a6c37a822102da1d6a1ecc3d90fc517ce0528ab685bb0ea416e45a191620eac46845238bea15543cb44cd87521f0c2aa8626899727542c9848703f60d72264c487091a165450686290aaa1f12248c795138e20fa0f2c7ff04de2b743d04141890e12342c985390b2a061429f8a0d0ade2b2454d84910c021d744e387b912921a440a083ad03c912465c381a88723219c3bb8b870f7d0e3e2f989c70c41079613685a10fb106a6010805107be121c0fd8a0702ce124401b82a9010a132c2648523099a0e3c1c88a571482156c0f281a88d731f1455486b88f3b1ecc40982230ed102de3ce83df016e1ec60b282b90865188e5c5862285c710cc3d8415182a20b8c3f4480f82222c222e7c5cf16f2250443a411b84ce046a073c02d01cd1e1e2118bfe805b0fa40164043889a010a1bbc38306ed)))) (q (q (q (ReplayFast.packedGroup 6 0x121c247859f0aae165450683d70a7e2c74077855b02110d762e68487091e167c2ab8595141a0f5c5f44037806e007c0108001922e000201bc2f9003e121c247859f0aae165450683d7006e245c05841338cfa1e443b781330f8d0d06243848f0b2a14fc4e380dc844313bc4e3869e833713bc1d089c7107104be0cd80d4816f0ea405b8849138e1e8205bc487155a1bd40974001818a1aac04080010de902c63ed83a90fc900de2478595030a15bc1a0401f806e0084500801f090e123c2ca8a0d016e0ea43e180b10ef502de243848f0b2a28343bb80b10f7d007e17c801f016e088405c433f87ca2cfa05bc2f9003e02dc110c6930b9902de01082f9003e02dc5fc806509061a4c1a8833102fe0ef4576815f0d5a15340ea40b7890e123c2ca8a0d0f7e07ec54a8b85007f026c0b28220803f007c01bc9170171007e0108a0100420be424380c5091e16540c2801f067e2ab405b401f8f7e07ec243848f0b2614e401b8595141a041c3df886710ca2a545c2801f007d0d061ef8a910f622a6a19fc3a910e90be648b82f885fb0be417dca01004102163c889c701090be61718b0e809301241d483af10bd0b8e19c82b5163d01265fd886480670124019419b82ca066a154c3e504b9086e41783b5087505e6243848f0b2614e40fd80370b3e155c2cd84d10b2a149c5378b09182607c422e845b0682133a0a0c487091e1654506817902822f2c39141d78eba0ea43b0417982821dba0b3c06b00ea076a0a7c3ab1069050606a8487091e16545068a07003a07ec2c985390a7e1ffc137855b03ae068410d8087029e05e417c80a8825f121c2478595030a164c40080b712be042410087ff06ba1d72084c7b907521eea06bc26f0ab6042432e40cf889e2bec20540b197960a5204ec4fd09d900fe243848d0b2a061450680b707520e42010c021013a00fc3268379122e196204ec03f070e0e04010891711a10146455824e804300fc01089170c21008601f848b00a2008404e83b107460bf426185ca813b172458c83ad0986191a010c051004200fc04e8917090e123c2ca853f09160bec03f89c70c39027606b8051807e008404e8051122e121c247859f0aae0e041c387910daa04bc5128742813b014401f802107020e1c04e8917010b01fc41d4051807e0e0401084870eee123c2ca8a0d08d61efa011c62506f2189a010c91700410006243848f0b2a283450380d5003a164c29c81fb006e06141ef80511522059c00f83b10b1e008c1d38000804302142458021090e00fc2478595141a0bf40588c21028102c61d68646810b245c01f83870702008424386d50fb207ec4274021807e02c40108917019d007e00e848f0b2a06141ef80511522059c2c78085055215c400f40cf819e09de300814186f21812067c487091e167c2ab8595141a122c50383d707820d8c1d5864680430084241845104d200fc0588487091e1654506859f0aae0274519838707021f6441d83d70ca20e940bf88c2804300fc058891700410276243848f0b2614e4100826f0436033c32e4021870e0e04243848f0b3e155c2ca8a0d021a1f642de85bb07be2a444ed81fb140e0f5c01081670b1e027432883a5000102c605880d7807e18941bc89170c4d02c601f8381090e02c43df837d091e166c2b28b5110ce0504207862a816300fc1c0872c807f00fc058861b049e205c05283890d9d02c601f8487091a165450680b10bce09dc06b85f484ef00fc058862d04ee1744243848d0b2a28343268c21049d09de127864d090e12342cf85570b2a28341eb83af0c8102c6243848d0b2a283401f80b1049e182450340b18162121c2468595141a00fc12785550a462f2c3a3423d970a08f40d08bcb0dc908f637f87f90e5107963a98bcb0f5102c601f824f04d202c4243848d0b3e155c2ca8a0d007e0f5c2aa81e50906114451985a083cb121c2468595141a00fc2aa811191ae028c3a340d79796093a058c03f090e12342ca8a0d049e155443540a382e22e1201fc03f016218342ec84930b2a167c2938557014617ac0f68a2501ae171408981cf02d217e206bc03f016218342ec84930b3e155c05185eb162a2894093859b09a216cc2d88107183a304c1e585e4814700fc058860d0926167c2ab85d9091608f40f98c1d0676028c2e283ad05220e9c30a812d184a184a051c1f30fd2186460e82690146185c241845114660e3c30a83430c1d028e05185f8816309dc01f80b102221994249859f0aae16742698595141a035c0f681e50a1a1a2206bc6770eb204bc28680a101ae085213bc111016200fc34e87150ece1ebc050816915ed0446058803f02220b8c13b84930b3e155c2cd84d10eb2289458a8c13026a09b422b87df0f690b8e13b84930b3e155c2cd84d10b2a28342ff82e283cb124c2cf85570b36146c0f242e380fe0b8c5128955026a1fca171c2e30ed909de249859f0aae166c26886f303e2304c584828d08ae04d413687df0e3507960f68a2502d2068c0688af682231c543d7876702d22bdc05287f681630444058803f0d421994265849281af067406b4111816200fc34e83b10fed02c60f2845109060444134803f091608f451982750926167c2ab827709060cfc60e898902a20cec096813510462cf453c83e501610cfe171880a84ef0eac38d81f3183a1fa419f8823071e) (ReplayFast.packedGroup 6 0x19c22f82db1749071e348867d17961a8a033c06708fa00041b6844907ce120c0e382c5059a2f9c13583c314660c445d241c7838e0d72033c06700020db417d82c7058a0b3400083e70906122c48b838310b2201409181f108fe15dc267835508ae09bc007803903662e9a17dc9170d99071e0008b21091608e406c833f0cd1019e00083e709160bec0008b2106da0fdc245806706ba0b9c180823901b207dc4ac89a712e626cc4dd81c700290d7624586af00010016224836d07ce2f4c4fb800506af06d4054416182c201121a5c1f30fd10d062148406867f2c841b6830103ee253219ec07d072e0712189c1af06690b561a3833283cb2d9c0f2822c814f0b542138307014d0bee22782fb08090b9622f803884a3300c08c8251096d029e214802705ca029a184c3ed08be18c4208841e82ab07240aa8b1485fb1bdc5f786fc85f72d1c21442eb985e22da174c4f30f210a1e14386fa85bb0e4c418415988be056435b89f5083d0b4e1f6845f088e106a0d0c48704022a720acc45f02b20fbc0d042ad862229a41ce8479095a0c72148c2ad06d90a1e1d083ab0e79008e01183a707621d0211ec1ef0aed08a61a3802e84431bbc1d988c0800f2c8c15784f0800b001c00281b5062a11120f2c35506d61d8c25c409d8d9602720c2c18507620e9c3c741a187da117c4ee8441050e2f7a0cdc1a509a9048e24284870d89021e0918087009a13fc07941858cfa0e8c33f4101877210e40808b1a82ff0ea44244179905a0ea44154175875e20ea0a8c6d311c60e8c467414181f20d5c189839e827b0fcc11481108267192c31a865a825f0ea42e44111861e1662081c42b05fe2712053c0a710b903660ac842f007102a61b68bbf09e100be01782d2814f0bac17440a39386256c17789c0813b0d2c3e886c8810b193c1d883a70fad008e33683a30cd5002e101800b0c7100860af81d4803b008c1c3838110c90006000801d101a000400e86ce803f05fc1e9401d922e021400e8001091600843508805003e2d7c36281510fd207c43b483a90ed90086042801d000200842498595141a1a84053807f013a02a41d480a281531ecc50b87f0813b000400e80850d420084053807f10660e3408384930b2a14fc50680c5013a0ea43da876d02d21c6a04ec7690fee1ecc3f8881d02ea07f450c81a70486020c04e40a790661a84062826900ca0cc4053817d02f6307c00740a78d42041c249859f0aae166c26887e307b207ac1638a2708ca169c19e845d06861fec2dc85b705220a34093850281471ed450b87f2810b000404280a310ae1b9c3ce82dd09f1028e042800110ae1e741ef82dd0c05027605482730139021600e80010916021442b86e705561c3a042c4930b2a06142b786a110ae0f7c30187b11591007e3fd83790fed007635380018146021400f8001090e0084127848f03f62a542ca859b0b3e2834268855705f2040c00e80a7022230841d180d88223203c36d401d87ee0074243848f0b36134409e81110eea21041d189d30dc2211a088c4bf17a9040e000824f03f6121c2478595141a007c3bf8bd70e65029e34380a70f2d036628386e28147028c000801f049e121c2478595141a167c2ab85930a7214fc11e80d8803b121c2478595141a2e142cf85570a7e1fe400e40d98efe2f2c39940a38002007c1278487091e1654506807f1792308408840518b420ebc0284085890e02142478595141a007c0008021049e040c06c80a303f6121c54a809b091e1654506813d15de0794111895f0f19040e000801f010a093c0518487091e1654506807f01b303643768c2111ad0366111868707621e5a051c487091e1654506853f0b2614e42cf855704790216000887d0002007c3bf8223049d007e042801f037e0004243824f03f6028c1fb80d9152a04bc00e81330b110076243848f0b3e155c2c985390b2a14fc50680d503f62a5400e826f13a20a340d08102826709842e6412f890e000412781fb152a04bc0538698825f000400f86db02230ea437440d98002093c00f81fb090e036435d40a38002093c0fd801f090e123c54a8595141a028c053811081471bb4243848f0b2a283412780a30ce503662b5886a816f036404cc35106e1021600f80010da1007e0008487003e123c2ca859f141a155c17e83d7049d01461d488bc803f0004243802100a204f400f800110d60ebc4304051800200de43583a910f1007e0288a788003245c042802105f2000401b8487003e123c2cf8557016e02641a08132816f021401b8021003e03141d483b10d0205e434a4099890e123c2ca8185141a1aac5d280d5140e059404d8099174a0d44227833917b60c241868ac5001e1b641668af8810b0bec17c8021000200dc00f80c500fe041c243848f0b2a14fc04283a904422c74077855b0f7605e43b8408580fe041c1fb8487091e16540c2853f010a066c19c8b1d061203bc562855b092204245af8ba702810006010801f0002008401b801f1402121c24785950a7e01fc05b807f090e123c2ca853f010a066c58e80ef0ab61dbc41e88730f7100de1ae802105f200dc349801f0b9a114c349833f090e123c2cf85570b2a14fc355812f01b90cfe243848f0b2a061450686ab174a281c1a8809b067202645ed8309061a2b14007833f0db10d7600f82f9006e1a4c1ae817f0b9a)) (q (ReplayFast.packedGroup 6 0x11422a89df08ea11cc02384b307320ad418b8461001a064420e80950855011e2608a46808b001c030809d08ae1304245845f015a09b414084b312ce01b40238045047501b61f1870700da123c54a85950b36026c29f84d102360bf407784db048a1c9a022c427008a0a4c02340ad8916099c260803500de04fc35e82a1016e08ea04ec09305b62c3a023c195084e011c03a8968808f109c0234093898200ea030c66900c2001c337406d83f607f4389406788da160c5068bd680370c7c00d406185561a3a023c19505e1011609d819512d2253c03580e10d7900d613381c315460a7a019c5ef05562002015c925124e06644814007800a0f94012838b08a21ad40038483006600ac22886b507ca0e2c5e989f704321adc1578a7318562b943498351077a076c257839b00f200d2015c69317a6308c01580eb008900ce00283e5004a0e2c22886b503f2001c241820304c216942388167005607640ed807917a2301c1428203153e275c6018251174610540f2402585f20db400284490d6a00941f28bd308be086435b82af14e630ac5f584a3023e29fc25d83bd15c90096012836d000a024c366400585f60274134845100da001400384830916011c056836d071605841f5803300ce03040de8a5900c20762019c38b08f611e40198a590ed602ec11684b114c1011e17d809d04d201b4002800709160a145e780d3059600cc11f8046813b001448b80ad06da032c04e40ad922e2c3c00382fb00da02b40a240cb80a21b1c35881ef0fd102b648b806d05960b0c003848307ce18e439b406d815a11442458b7505f602b422880e5000e120c2458bd3019609a4228806d1845032e1348203050a0acc2d28c2b00c219d427440ad815a245c2458b75068212843bc8b0e815b00140fb848b0852039448b82fb00fe2f4c0dd8b0f013a05345398338813b014436386b106962ff2019c061015a00ca033c23f0231011e130828506b22f3a012c6cd0c660272002c007000a03a4012826701da0f940338423008e07e454c807f037202a416184830c72032c56040d3835a03d406983e9071503b600280ed000d05263e58b0e828b0b2c1618144823311e411540e981d207d40038005004a03a453286450916120c3418aa108c20f9409f806f0f960b745d0898b02322d645ba41458c721cfa07fc22f09e903b62308a6481d72f4c16882b1150a06f2074c025000e13041418642815308140b1406d88522dd401589ae804b0094366404382862094206402582e6001a002c00506da001c0128149008601d4587848b00da02a417f4043800a010c58740a9827603aa021c36d0916001c0028025029201b41b68b2105fe2f4c4fb8429045e0a74021827f015203a2075c22f01d500960028025161d01b616582c309060f9c5fa4025804a120c1f3836d0586001c1658bf48087112431e4025804a05640fa8449098201b2012c15906da27dc5e983e7164211240038483091603fc214802500f2010c0748ae504fe2cb420a89fc808701bc0ce86bd036a2b7c2224025800e05641b68005090603b407482030b4a0094021828681db120c22480ff000e2c841f38159091610a40ce836d13ee2f4c0548b59027e099c1b6812100560d5a054c48308922c841f3819d01da06d405680a881ff05641b68bd307ce2c8422480070906039407f819d036a086207fc9f701d203fc5c040ed8906112459083e7033a05141b680ed036a0094054419d840609fc5c08b2d08fe10541cb843e82b3001c0ac826506da1124241829703b600ac16885a50562087a0acc36d13ee001c1178b5917a60f9c22484830292099c5f184ab0536048401582d101520ac438f4149800a1b32072c48b0d5d01b613281db00da0a9a002c449090627b4263800701ca097c14186df02920012085c283083103a61f3844917a62b940da844481cb112424189e6800f001c48b86a681a70b2c16180f4800f245c00386b0812b0d441de857f007500563a183a30e95001e00a800701ca034c587401581ca0054241845113de000200ac0e5090e001c24780e90b3e155c04a848b16420db400a810b1606026c181812d1312216417b8b1e8217114431e4015800e03941828451091618f41f3836d0906005410640e981a6001a072c095090e2a9c48b80d985d20ebc1d4878a81931e5c1d487a4812b245c40040938892024a003c375000e1a3c24381fb091e165450686cd098e025406483b30cd22f5c55987888193025400386cd098e121c2478595141a120c33581c704ca0b5a04ac6cd090e123c2ca8a0d0d1e07ec0038c2109060ebc3348bd701d219ea049c45f0d6e238457240678846300202ac3f50a69010e4d38959033a26ea003c48b0002019c003823906da2c8422482c70d26059c06c82c507ce2cfc0df8483008617340ac8313001e0d540478095085211fc35b8093064a076c03c80e50192042c17f8054812b02545ab415984c206c419a404386220dec0d7800f03c613ec1cf40078002019c02181ab00020db4590815905ee019c1f38483000e06bc5608355166505660008067008606ac00080670086056200ac1bf16420db41fb82e7060208e406c8014841b2f4c4fb820d180d00564d389b3002a25620accb21091610a422483e702b1019e00080671642036419f848305ca0d441de8309095e0934175433f8002) (ReplayFast.packedGroup 6 0x151426e84e5003225b4035894f12a630b40098121022a260a03ac21700ea26fc4cb8197024614ec288897509b201ac4ae8c2d0026048408a898680eb02d410b81e700ea09e40938993032e040c4cd40758302085c2a385450a2a13940c58123129e05bc0358971075a015a015ca7b03660b640c9827f042e24dc49381e701fe151c28a818b024600ac03a892881ff09fc49b82410512085c13d40f385b20d3c24c80f30906109c0c0892502b21c02079ca7b0366080c16c8193170209fc11680f316ba03fc225843508fe0dac31d8b0e81ff097c43740f384be29ec0d9820305b2064c07f8be1069e126434d8c0707ce10d421381810956100c14d80030abe26044be812101e50586037807d065d05660ac87ed17721d920acc7550fda1eaa0aac267029b120c4b2414789061e020a2c2cd06da30420a0c25904ae10dc107413b82ca00d2098c1ef03120bd45e5412b83da04aa033c23d00ce3062097c1ef025705a44a3854912a9009e0e88026824b05f40bd800e8247077c0cb818a8243198409880b482371e4c5ce87da823313e4124411180f600a2085c8190752209a049c26308960c44535899f08ea0f44049410382060e1c1c08742820717841bc85e2820307b40aa40f58256144a079c5f10bed03b62308bc081cf2d4c007817d01cd03ae1d788dc81d3120425e8146813b0d4404e40db8622036a04ec48307ce0272072c45701c30f9c18e40d780c607c427740d3858a0b3431c40cd82e21d5a065c2b9158d031e46f83a911e903163a883a90e91005600a83a10ab1030619d832881770994085407180e21e441d88680815b0fdc05a83a9017605b405640bb808205c40eb40b7875a04ba056c1770e1102ae1d188e881530c3c51c40a78fd60ea43f040a390da0ea443d409d86220f0a04cc48b0f9e28ac4034071875213da031cbf900e100ce01986b08063018c0184023922e008a04ac1af03a9024e225805d065d00fe0a0813c80770194134844b035207543f18a79023a06bc03e808b065e2b7c1994023801a000426f800d0002008c04a80930075008e006800109be008c01d883317d22bc401f8b42812b112c24584870246029c4024093891e008c006883317d2167c2ab8595141a0f5c360836300e32dc4431403b801a000426f803a80b3112c1318059170629aa02cc0f9055900ee277822317d10036011800d09160fdc02c803b011201dc038808588a6099c260808913f227940328a791862022c04980850545024e082831d0966298a044c4c1050201ca03bc1f5158615e43f1403b804604fc245802304ce130401d82a7047601dc1408093024230c404480ab01320412049c00d00ba008a01dc3f700ee0a042608023001a099c2458293007612ac4f0893500ba27ec03a807d120e10ac4988a11065e024c090808b16b1024e4808107018a12a4045832110e204141ca836e807701dc1408023001a099c4fd805d0242022c082807d00ea112c14984c107ee0ef419c835100760c8c1b7846108260b84051802680ef008c006805d0046099c006848b09820a8402c823b0546048461880ab00ee01fc05b8104810b12e403e84a5020901de260844b0a3e11dc25b807d065e0c4421e8255020901c609d823b020607d4229806515861f8c0d7818305920b52030c3110896017435e8ac704520cba02fc27707020e1c3ec4059877600361fb8059006a0594006805f00c213e424583f70dce1f3c5cc8487100e276c5a683db07be0c54127837f05a501862498595141a00d40b280610ade01da030c80100bf008c1fb8059043a017a006c00d169d017e0a183d50dd62b5202dc09301e901660c08034804701840118001012a021402c809d090e123c11180d502ca017c02d85950ade112c080831100e21adc15c83f9075a1e8a04ec487091e088c06a859502ca15bc02f805b08960c4403886b705720fe434240598152021404a848700460004030848f0d82165429f84df013a035c02c40a98046000403084df174a02140118223000210b404a806109be02741df8059090e123c2c985390b2a14fc360826f17ca27440d0865d01e6031c290850902490276011860a810b008c030800109be0212038c32b00e22b1a02fc05f0199025635280610046000408086a0812706cc5fb40238046024c04a80a9015a0eb4233809d0e8502b6233809d0cd502a604986a0813b121c298836715210256355809387760182011c0950126008c15586788047008c0308ba508a60c4404e86b705722b3c36c402380c2040415580228127093c04986aa814f0fb422f823705c20b3a04ec05f158d024e0498060812b025411183f7055613e433083b10df1025648b86aa81270404042405b80b60212030c68f00c2059427c406d8d2609aa02dc2230309011e1f880a8808b0fb4443404387e6044201ac035008a018402381f514ca117c322806f0f96010c5874047806a0114245800709820a0c030818f04ce04fc03e806f00ea048458b80a6808b018401a82830afa052201ac03500da0a040228061008e117c171805a808f0184022806d008e1182036c09300c200d4022828100b7099c09f863d00b62b4c4c54047889a18f201ac04500c2130424581f500690116030809d008a011c14084b3161e010c0388b30808f1304245803500fa27a45874045813a001c03084c10916))) (q (q (ReplayFast.packedGroup 6 0x130425e80b9013e07cc243800101ca15da005c4a300da0ef4125400380f2027c00186cd00161aac17682ab029a0202005c0b900de00b403c809f174a1b34176807b0102120c048808d00d601e435586cd089e120c04f8003174a06dc2048bc7001601c4033812f08ae03741018bd10d7e2d92005c48302f62cfc00582a8811b027c3668ba50db210a43f482c7036e2f1a016c0b900f2027c5d286cd011a0204241802d00de024407182cd17e902461f383e5178e1fa436c408d85da01ee03c809f05561aaa03cc0030d9a120403d808105da01e424e80b903e612f42558453015a022e0c081f7134901e603d808105da120400186cd00f21254118851f0d5602e45e388ef16a901e603c849905da01c40f7807b010205b40fb8181134501e624080030d9a114c03c407b8902000c366844f00f312f42554075889e12044e583e500d7034c60340038d56000c035406f83e60bb201acbd7042a07fc03a400380061b6401a806f05d901d60f685570a3a2c545128075034501ce0b481ed00f101be0b481ed0d9a0c6c039808100de01e62c185850b16149c50685190aae073c5eb821503462c5451281ff00eb034409384e707521412039c1ed164a0aac3af809e80df1b345d2881b182603945e340358172097c07e8ba48007000c05c826504be00d403880dd05b22f1c09782ec8007000c035c69300e1000e17681bf051209ac0398081030201ac1d486ab0556027c0b481ed037e0a2426d85170a9e2eac146818704da2cb41198003167607dc4bf406b837e0a24135807300de01aa039c1bf051209ac10184a7174a0f94603406f8d560204155809f075a07b426d85170a9e2eac146850d030e09b43238233165901ae3558169040606fc36a86ab0512129c2518ba5180e0f94040818105561b741e78a13029602dc2c88385026a263201ac2670d5500be3df83a90f85006600c8a7904d22854045802f03aa2b0c0be817b00fa1d6a017c01914f209a450a808b00ca120c0178125058a0cc451c82b704a62a22017c01914f209a450a808b006a00bc6088a5907160b1400781ad020900be3f182690032285453c808b006a120c07c833d02bd00660178019006a120c1f3808e806b00d41f38b3f024a02540074035858a02a200cc03504d2019408f802f09060f9c00c809709f500be0328269090600bc5108035063201ec0358b5301ce03dc576811f096201e40468365158501ae5798401035100d622882c517e500be03d81c4803304940d4401380320016009800510a223741d189f311d100260b285570799001600c802f04da00243f7800510fe00d402ac055013628642978a0d0b0e153c1ad858c80ab01941348a79023e04b429e40098fde001443f87ad001223dc5578a170a6a283429584d10a9e07c44e78b09128e073c55f828d034a04b408988f900a620a413686ef0086115c6094043896e12ec25084a31806110c07d811c801300d4002887f0f5a07c4004826d005f23741d483a311e61b7c47440098fde001443f828d0a9e14fc2c681a5034e23e446e83e706f602aa002c019001200142608072801300241408850801323740048241074623a41db863b03b900ae0f78bcb02d20152002c00500331bbc1d888dc800b1fbc00987ad006a00142978587003200ac02e88848033004c3d688f912be00644284005805e23dc0028b87105100d607588c0802723cc1d488dc800b23740028009875223ca002c01311d21584110800510a21bbc00488e901e21fbc02188f7019a05740d2806a801301d4132803508961bbc002809114d2036c51d8009040e024c239806e81270244531831d0966105a048c44b08ea27ba03ac00510a21fbc02188f7006a1bbc557807500d700d4002885100d623a410884d506f603bc51d847b0b4609b420b406b874e1bba021c0350dde0014428848307ce1fbc0358ba101220db40db8165024a23a402180f105bd024616288dd03a602aa035c005006a1eb43ab86ef10a21fbc0b4806b00eb06940ae80ef01e2165c474406b87ce0dec1d388e8806b001442888f9006a1eb43f7812f0ead00d637787ef11f2099422980bb000a214411787570cbe028450c85350ac62d5447b848300dd00163f78a7b00d606b4101827f000a064c113400580d6097c3ab800502e223dc2418451006a1bbc037c9e7075a23ca01ac06b08a2120c34d873911d20e844794005800a08bc32f806f042900163ab827f14f601ac0d68091034a001447c82030a6a158c2b38b55006a23dc1ed8483028e301c59f88e9074a2302037c0a511b901ae00288f914f6069413f87ad0eae1fbc0f78169039214a429285330a962f5c2378035858210c2017c7ef098e099c241851f11f22f5442881fd003215042998bd70ead00660fe81a70842090c077826d003100ae0a18085098e050c1a28267098e296c47b8aaf005604f446e851f114e00bc15e8181124100ae46e8093015500662be814304ce01bc08e401387462372002c0f304be29ec0d982d90026120c1f384490956120c12f820303262e040488be108fe0a6c0a38c0713ae00a40a28004802703cc12f82d9069e12642138181006a004c49284c10a3d004e5c080f3069e060401a844b09320b64213802b0806097c28f831b14f606cc0c9827f04820a2410b8be1045e0a5c14d8075136e26c44c8828b0a8e) (ReplayFast.packedGroup 6 0xc0058007037e099c00d80af116600fe01f813f00c101063a783a90e8d00f647883a911b500ce41f83a9109500ae39283a90e45006e0038177001606fc001801b1166023422581370d52031a00dc00b0006099c00d802b01f20a040a0402b8006082c003817700e207f426d846312ee1ac428b85830d8e07bc60c83ed08d2068c0cf845705de061c5a4857a8037000c00381bf00fe05dc019849900362a6c2ba853700562e1413a402b800e05dc23381ef0412005a00dc00702ee00ec367801b075223c43a78bcb03de14d4231851b09a20ae415e81a308d2228401e833b084a0c1a00dc03b000e05dc001810711a21d1c5e581ef005614d4231856309a20fec23483e10686006a01dc003000e06fc03f884107522132019c003000e06fc03f817701660f742b685750a9614dc0198041093200ea020c54b000e2f2c0fd8b9704260d7c1b487228077001c1b480168067001c2858231170e1b3a00bc7f107521fca005c0170016005200bc00304ce005c0578c0e802f2c3c001801702aa086a005cb0f000e000c225844f06e62f1410d8067001307bc0b68208800f001c0058003001200cc09f80848067001c00580090006022403b402182fe20f2005c003000e002c03d80090082075c155815510a9002e010800700121314240800304ce288442a80c30016082c06481d703fa02b42754021800603a4003c00901b20524353800304ce001c2628ab10bde0d4c02880790d61001e4598007005a1654506802100e2200409d8a1680432c3c001869b000f003435385ef000e00660b280d5100100260018009161e006430f800900e201b40048019005a00842ca402d961e22cc2478493090a1b1c014c4e1169a0bfa010ca0d1166200450b8165000e00ca00cc009161e0e34024806d116600b4001810700021a9c2168487091e16542c9853f0a720064038826f034227442ad8be5010e197200cc0f901790026036802d000609a400c8009075200a460780a30076206405380471086016407c8a6d0042237a01dc06d005200241d4802d014600640538091026e07f40518c0f0032000c062817103e613ac04088de80530024036802d0032008c0018065007601540b284f9173201ac014805e80d7124c4ec809880ab00641d480550f7e0aac14a405580061f8c0f580308077000c0318be909f201ac018400980da00b400c80090046000c051810b00aa042c0518c0f0032000c134805901f229b405388f50043285404d881f025a281c0b28a0d0fc6153c5b4400980da00b400c8009004223d460780030c3e04dc05381fd05e613aa010c4df181d0026036802d00420024416806310ca006400180650f8600ec43c809506ce0d8455b409581be2b241b1829880772b1c1e282b9159e21da010c0190006187c00bcbe905560052004c06d005a0064004810905561c92004c06d005a0064001806504d200245f484f902ca025a004c06d005a000c00c83510012005c0b28b990fce0f1408c84e100bd005e229826903aa1f8c0d2803b035201f40b08a110042093c50a830d0572127c24b855d1809002600484f902ca075404a80170076057a04cc3ff01960462014c351017e026200cc00300321b0c1938029013e029442480a10fc9029600180190c3e086a050c0030032086c00484e1021900260fe8493156e2d6c004859e813f00a40018019064e1b0c10d800110ae016442480470fc900a60018019064e1b0c10d83a90052000442b8059107a011c3ed40298752000c00c83270d86086c032845300521f8c0f5809f09262c442cf826d0aae20241a6883d01362adc3ed409f864e086c001810d02660f241e383510e220b541a3813905ee2662014c00300320ea4361845304d21f6c04f8028806300c41e583c7144500c651383c9091100a63a2818303e600a4018812d0676122204fc16500060064193821b02ae054c3a2837b03e6235c3f488d50c3e20f40fe8b5b169a04ca04bc1d5012a069404d834d023e2dcc2a74095943214bc2c381fd04d207543f181a503d6091c58680ef025a2852048c8b3181e000c13480f914da202450a809b04da04b4147854f141a08540b880c480ab04dc053804784de0152016c0d900da2ff40488855089e01ec0eb800309de02340058047058e2ae40168485091e16545068a1702ca0252023c06d09de0364001808d00f62ff4048885503ae002c0fe837716b605940238095808200b403d80d9052207cc3f480c8808f120c1e283e50002033c0dc82cd01a6011c12e409180f6075c155804080f71e641d487a680db01ec5fe806d03ae01040488165015a215406c844f1192024e26f83bd01d902460f9800301b202340058a170a6a2834268854f097a286c1368bcd096d023602c807e80f7000c074807a8103019401d8311158e05940e282b9018101ee001826909021ac425e88cb156201442f783df009207cc3af8b2b100101e6233880080e301c40ba883680e30ea40a7406f87260472036c003161e03a4277406b82ca0d22033c69f108900b63d183a90f29002e3b783a90ee1000e35582ed00061a843668ba503f6002c040897b08ce1b641e28bc68017000c35082ed174a1b34241844f005a12ac00580b904ca097c03880dd026204bc36c8bc708be0382005c483174a1b34227802d09560a24005402d85da000c35086cd174a)) (q (ReplayFast.packedGroup 6 0xa52008c00f000e002c00281f104de135c53e81a70081003e00880050016001c0f8850f09ad002e00584df000a00240038063001e019c137801317d1003e0048005042e002c0018015181e008c10d8017001e00e200bc009000e06fc00180050016005460780d7090e115c2bb400f83660f9c24182630ce2005c02d800f1502023c5f14017828a044459e4015890212f4061401394fa0052002c00500be0014001800b000e06fc419808d002e07f400d8275025605a45eb86cf0a6a0c4429583c51816004c0d2855109e2215a00dc0050012056a009c005102a0ea4411400d801200da002c00b001a004c00280a700362fa2002c0130906002c18d8009000e000c00284bd018600740bc8067005601cc03a8c190052115c22c80e1007500762418003001612f4061844f000e06fc00e8021013a0052010c00b000e255429a84d10042009407040218012001c0318a7d1836306200ec009000e00740318bc50256005200ec00b003701d40494019825e001a002c00b0012001c00180a3181e016400c8005078a031c09580c48033001c00c81690189006660780590012028c0038003142e14d4506852b0ace13442a781f1139e0da46098b09051a073c0d28027018d004e00380130032006c607832700b205dc11a401b8902000c00584bd01860074010801b000e002436181f10006285c0878535141a011c29584d10a9e273c0e78c1316120a340d2802780a6115c096826d008500762408003001612f40618009000e05dc05985750a6e285c15d81788033029c0098007002202c400e801b00321c2a00ec0a700260ea40588011000e006c3848019804e02ca009c0130fba029c058800b000e06fc0018481097a12d45f48011015a04241e2830b049d004e0058007000600640bb801d02a2004c24084bd005207f450b84630a6a0ae4295802d0ae600f2016c51f158e014c08b819b039900a6001800b000e06fc0a8808d00650076003800b037e000c00e802900fe0234142845f166e303a014c00b0012001c0bc813700ce0f14015803b057e009e0f6875e803b001c0bb8a170a6a14ac0fe857308c6136c0058009003a0f140228063002a06942a9401d8b06145c0048007037e031c00e81ef08d2068c04582ef084a009a00ec5830a9e0024003829507fa1d3a00cc00b0012001c0df80030d86086c01f808d078a0084023812b00a900360068019091e124c24280150916138401481c08033001c006801d001206fc001802d085a01fc00a838d003205e40d3802e8033000c00381bf085a01fc0058019034e00aa016c59f0aae166c26885950a4e001c00e8223001600240df8003005a018c10d8bc50906035c1128c1313a62c241f3828d0946115c19d812d04da2a3433884bb167a069402d863914a211fc029806e805b001c006801d001606fc001838d011a00b400c802f8b3613442ca853f141a0024001810702f22864522858d0252020c0268501054a09f40f481e108c900b60048295034a013c2cf85570b3613442ca8a0d0016001c001810703e200c41128c1313a62c24146852d03d20cdc093803b0b7e23443cd8502803b002c5f4801d09be093a00ec48b0006002c00381bf17d202340848011034e07c43f487dd003200a4249401983e216542cd859f044a149c26885570942128c5288c1313a62c24146805308ae0cec096826d023a129425d400d8916002c18d8007037e000c083800d17d20234084801103da00642ca859b0b3e149c2688557051a09cc00e827102ca05ac00d802d049e069c0e5804b00ae138c60983fd08b616d4034402d878a0a4200ec5950a4e0044001800b000e06fc5f4808d021207244a381a5049e14b4112401989162fa45c4849300521f72008c009005d0036005831b0012001c0df8003020e05a40068063011a05e450b85370b3e124c270801c801b05a40f6800d091e2e242368bd70a6a146c2958bab034607240e7818d002203d2006c1ed02d216542cf8527141a00d40e7400b800e1ac400c88b3100205a4006800b0d4d006600386b1003205a440040199002001c00480490d622c3c001800d0d4e00640388a7d142e09b429a8b3709a2009622b8c188033098c10180f91012096c13681a502010036003800900921ac40f68b0f00062f2c55f85810a6a01c4136852b04c603e43e08258801700240248b0f000e06fc001848b044600b42f785950b3e0094506855702ca085450b809b0d1a01c2004c00b0012001c0df8051001a1a9c2f780190049014600581488037001c0df80ad016a0ea408d400b8006002c00381bf011a00240aa801b00a200340108857008e121c10081a7155614fc12380ef13f5014626082830d062a8409f89fb00ba190c07b83950d7a01f45ac832c807f23ac1d488d48037055401f40098036029c00d88010006099c057844f0416014400d8007049e01841d4870b00121f92030c7db00121c2202fc7b507521eca028c01b0016000c00381bf10020234084401b8016000c1338007037e006c241805100b213140578a21089201fc0384059800e06fc00188b3011a04da028c0030036120c133800702aa1304255844900a204bc358401b80360c9c00185ef0416011c0058007037e0234010812f00ab1d343a240478ad223b200dc00304ce002c00d80af000e06fc459808d026e011c24d80c6808f) (ReplayFast.packedGroup 1 0x917000a001c0048003037e002c03f800d042e000409b8067097a007a006c00900160044006800f0032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18321 : (runProg 6 (evenMask 217) (s18321,get4 s18321 0) p18321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h72 h84 h90 h106 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18321 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5446,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u57 Z1248 57),Z2602,(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R u1 Z389 1),(R Z5653 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u127 Z1583 127),(R u126 (R u121 Z2992 121) 126),Z4930⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5990 u28 28),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z1860,Z3447,(R Z5071 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7093 u52 52),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2258,Z3823,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5488,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1373,Z2694,Z4820⟩,⟨⟨Z452,Z5689,Z452,Z452⟩,Z1655,(R u126 Z3201 126),Z4955⟩,⟨⟨(R Z704 u110 110),Z6370,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1937,Z3522,(R Z5100 u84 84)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z7510 u52 52),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u62 (R u46 Z2351 46) 62),Z3866,Z5292⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5547 u106 106),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1447,(R Z2767 u125 125),Z4855⟩,⟨⟨(R u107 Z535 107),Z5745,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1734,(R u127 (R u126 Z3294 126) 127),Z4994⟩,⟨⟨(R u72 Z799 72),(R Z6690 u108 108),(R u72 Z799 72),(R u72 Z799 72)⟩,(R u56 Z2044 56),Z3593,(R (R Z5149 u84 84) u106 106)⟩,⟨⟨Z1077,(R (R Z7746 u28 28) u52 52),Z1077,Z1077⟩,Z2459,(R Z4733 u84 84),(R Z5344 u90 90)⟩⟩,⟨⟨⟨Z290,Z5604,Z290,Z290⟩,(R u126 Z1535 126),(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z4904 u84 84)⟩,⟨⟨Z586,Z5817,Z586,Z586⟩,(R u107 Z1799 107),Z3357,Z5031⟩,⟨⟨(R u65 Z856 65),(R Z6867 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u46 Z2147 46),Z3703,(R Z5201 u90 90)⟩,⟨(R u7 Z1137 7),(R u57 Z2515 57),(R (R Z4758 u84 84) u106 106),(R (R Z5380 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5456,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1279 121),Z2611,(R Z4795 u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z5665 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1606,(R u57 Z3033 57),(R Z4937 u90 90)⟩,⟨⟨Z653,Z6174,Z653,Z653⟩,Z1871,Z3472,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨Z926,(R Z7192 u28 28),Z926,Z926⟩,Z2262,Z3830,(R Z5258 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5501,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1390 u123 123),(R (R Z2717 u84 84) u120 120),Z4832⟩,⟨⟨Z462,(R Z5709 u106 106),Z462,Z462⟩,(R u1 Z1668 1),(R u126 Z3208 126),(R Z4969 u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z6526 u52 52),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1969,Z3530,(R Z5111 u84 84)⟩,⟨⟨Z1044,(R (R Z7529 u28 28) u52 52),Z1044,Z1044⟩,(R u62 (R u46 Z2360 46) 62),Z3973,Z5299⟩⟩,⟨⟨⟨Z182,Z5566,Z182,Z182⟩,Z1475,(R u126 Z2803 126),(R Z4862 u106 106)⟩,⟨⟨Z548,(R Z5764 u106 106),Z548,Z548⟩,Z1751,Z3323,(R Z5002 u106 106)⟩,⟨⟨(R u72 Z804 72),(R Z6754 u28 28),(R u72 Z804 72),(R u72 Z804 72)⟩,(R u72 Z2071 72),Z3611,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7810 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u46 Z2467 46),(R Z4741 u106 106),(R (R Z5353 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z5612 u106 106),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R u126 Z1546 126),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4910 u84 84)⟩,⟨⟨(R Z596 u108 108),Z5830,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1820,Z3380,Z5038⟩,⟨⟨Z875,(R Z6936 u28 28),Z875,Z875⟩,(R u107 Z2226 107),Z3762,(R Z5212 u106 106)⟩,⟨(R u7 Z1149 7),(R u121 Z2541 121),(R Z4768 u90 90),(R Z5399 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5466 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2642,(R Z4803 u106 106)⟩,⟨⟨(R u65 Z424 65),(R Z5670 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u46 Z665 46),Z6294,(R u46 Z665 46),(R u46 Z665 46)⟩,Z1905,Z3498,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z7421 u52 52),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u46 Z2302 46),Z3854,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5524,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1427,(R (R Z2741 u54 54) u61 61),(R Z4839 u106 106)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5713 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u65 Z1694 65),(R u127 Z3247 127),Z4979⟩,⟨⟨Z771,(R Z6550 u28 28),Z771,Z771⟩,(R Z1975 u110 110),Z3564,(R Z5121 u84 84)⟩,⟨⟨Z1058,(R Z7586 u52 52),Z1058,Z1058⟩,(R u62 (R u46 Z2367 46) 62),Z3989,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5579,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1487,(R u126 Z2816 126),Z4876⟩,⟨⟨Z557,(R Z5770 u106 106),Z557,Z557⟩,(R Z1760 u106 106),Z3335,Z5008⟩,⟨⟨(R u1 Z823 1),(R Z6808 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 (R u107 Z2121 107) 121),Z3616,(R Z5176 u84 84)⟩,⟨Z1103,Z2488,Z4747,(R (R Z5363 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 (R u71 Z364 71) 72),Z5626,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,Z1555,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4915 u84 84)⟩,⟨⟨Z609,Z5843,Z609,Z609⟩,Z1833,Z3415,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z879,(R Z6990 u52 52),Z879,Z879⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3778,Z5228⟩,⟨(R u56 Z1197 56),(R u121 Z2548 121),Z4777,(R Z5421 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5471 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1363 u28 28),(R Z2660 u123 123),Z4808⟩,⟨⟨Z436,Z5683,Z436,Z436⟩,Z1650,(R (R Z3120 u108 108) u123 123),(R Z4948 u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z6334 u108 108),(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1923 u69 69) u103 103),Z3510,(R (R Z5092 u84 84) u106 106)⟩,⟨⟨Z973,(R Z7481 u52 52),Z973,Z973⟩,(R (R Z2342 u110 110) u125 125),Z3861,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5543 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1442 u84 84) u90 90),Z2757,Z4847⟩,⟨⟨(R Z517 u43 43),Z5732,(R Z517 u43 43),(R Z517 u43 43)⟩,Z1712,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4985⟩,⟨⟨(R u72 Z795 72),(R Z6622 u52 52),(R u72 Z795 72),(R u72 Z795 72)⟩,(R u7 Z1990 7),Z3572,(R Z5131 u84 84)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z7641 u52 52),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u127 Z2430 127),Z4343,(R (R Z5330 u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5596,(R Z270 u8 8),(R Z270 u8 8)⟩,(R Z1497 u125 125),(R u56 Z2826 56),Z4885⟩,⟨⟨Z575,(R Z5777 u106 106),Z575,Z575⟩,Z1765,Z3351,(R Z5016 u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z6844 u28 28) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2128 121),Z3620,(R Z5193 u90 90)⟩,⟨Z1127,(R (R Z2506 u108 108) u110 110),(R Z4753 u84 84),(R (R Z5375 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 (R u71 Z368 71) 72),Z5634,(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,Z1574,(R u121 Z2961 121),Z4925⟩,⟨⟨Z635,Z5864,Z635,Z635⟩,Z1848,Z3425,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z887,(R Z7058 u28 28),Z887,Z887⟩,Z2254,Z3801,Z5239⟩,⟨Z1235,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4784 u90 90),Z5435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5447,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1274 121),Z2607,(R Z4791 u90 90)⟩,⟨⟨(R u1 Z392 1),Z5655,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u127 Z1586 127),(R u126 (R u121 Z2996 121) 126),Z4931⟩,⟨⟨(R Z650 u69 69),(R Z6022 u52 52),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1863,Z3469,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7105 u52 52),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2259,Z3827,Z5250⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5489,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1378,Z2695,Z4826⟩,⟨⟨Z453,Z5691,Z453,Z453⟩,Z1656,(R u126 Z3203 126),(R Z4956 u106 106)⟩,⟨⟨(R u7 Z707 7),Z6382,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1956,Z3524,(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z7512 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u62 (R u46 Z2354 46) 62),Z3868,Z5293⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5549 u106 106),(R Z163 u8 8),(R Z163 u8 8)⟩,(R (R Z1469 u30 30) u61 61),(R Z2769 u125 125),Z4857⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5761 u106 106),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,Z1741,(R u126 Z3302 126),Z4995⟩,⟨⟨Z800,(R (R Z6694 u52 52) u108 108),Z800,Z800⟩,(R u56 Z2047 56),Z3594,(R (R Z5150 u84 84) u106 106)⟩,⟨⟨Z1079,(R (R Z7761 u28 28) u52 52),Z1079,Z1079⟩,Z2461,(R Z4735 u90 90),(R Z5345 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z5609 u106 106),Z291,Z291⟩,(R u126 Z1536 126),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z589,Z5818,Z589,Z589⟩,(R u107 Z1805 107),Z3372,Z5032⟩,⟨⟨Z859,(R (R Z6879 u52 52) u108 108),Z859,Z859⟩,(R u46 Z2149 46),Z3706,(R Z5202 u90 90)⟩,⟨(R u7 Z1141 7),(R u57 Z2518 57),(R Z4761 u84 84),(R Z5390 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5457,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),Z2612,(R Z4797 u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z5666 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1614,Z3071,(R Z4939 u90 90)⟩,⟨⟨Z654,Z6178,Z654,Z654⟩,Z1879,Z3491,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z938,(R Z7297 u28 28),Z938,Z938⟩,(R Z2264 u43 43),Z3832,Z5261⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5511 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1391 u123 123),(R (R Z2718 u84 84) u120 120),Z4833⟩,⟨⟨Z467,(R Z5710 u106 106),Z467,Z467⟩,(R u1 Z1672 1),(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4971⟩,⟨⟨(R u7 Z722 7),(R Z6538 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1971 u110 110),Z3531,(R Z5116 u84 84)⟩,⟨⟨Z1046,Z7541,Z1046,Z1046⟩,(R u62 (R u46 Z2362 46) 62),Z3975,Z5301⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5567,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1476,(R u126 Z2806 126),(R Z4863 u106 106)⟩,⟨⟨Z550,(R Z5766 u106 106),Z550,Z550⟩,Z1754,Z3325,Z5004⟩,⟨⟨(R Z807 u79 79),(R Z6783 u28 28),(R Z807 u79 79),(R Z807 u79 79)⟩,(R u72 Z2074 72),Z3613,(R Z5165 u84 84)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z7813 u52 52) u108 108),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u46 Z2469 46),Z4743,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),(R Z5613 u106 106),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,(R Z1547 u90 90),(R u57 Z2939 57),(R (R Z4911 u84 84) u106 106)⟩,⟨⟨(R Z597 u108 108),Z5838,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1822,Z3382,Z5040⟩,⟨⟨Z876,(R Z6957 u52 52),Z876,Z876⟩,(R u107 Z2228 107),Z3763,Z5214⟩,⟨Z1182,(R u121 Z2542 121),Z4769,(R Z5401 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5467 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1312 u28 28) u58 58),Z2645,Z4805⟩,⟨⟨(R u65 Z427 65),Z5680,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1637,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4944 u90 90)⟩,⟨⟨(R u46 Z667 46),(R Z6310 u28 28),(R u46 Z667 46),(R u46 Z667 46)⟩,Z1914,Z3500,(R Z5088 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z7442 u52 52),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2334,Z3858,(R Z5271 u106 106)⟩⟩,⟨⟨⟨Z87,Z5525,Z87,Z87⟩,Z1430,(R (R Z2744 u54 54) u61 61),Z4841⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z5715 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u65 Z1695 65),(R u127 Z3257 127),(R Z4981 u106 106)⟩,⟨⟨Z774,(R Z6558 u28 28),Z774,Z774⟩,(R Z1976 u110 110),Z3566,(R Z5123 u84 84)⟩,⟨⟨Z1067,(R (R Z7593 u28 28) u108 108),Z1067,Z1067⟩,(R u62 (R u46 Z2368 46) 62),Z3991,(R (R Z5317 u90 90) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5588 u106 106),Z247,Z247⟩,Z1490,(R u126 Z2818 126),Z4877⟩,⟨⟨Z559,(R Z5772 u106 106),Z559,Z559⟩,(R Z1762 u106 106),Z3337,(R Z5013 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z6816 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u107 Z2123 107) 121),Z3617,(R Z5179 u84 84)⟩,⟨Z1108,(R (R Z2501 u108 108) u110 110),Z4749,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u71 Z365 71) 72),Z5628,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,Z1556,(R u121 Z2951 121),(R Z4917 u84 84)⟩,⟨⟨Z621,Z5845,Z621,Z621⟩,Z1836,Z3417,(R Z5058 u84 84)⟩,⟨⟨Z880,(R (R Z6997 u28 28) u108 108),Z880,Z880⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3780,Z5229⟩,⟨(R u56 Z1200 56),(R u121 Z2550 121),Z4778,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5481,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1364 u28 28),(R Z2661 u123 123),Z4809⟩,⟨⟨Z440,Z5685,Z440,Z440⟩,Z1651,(R (R Z3121 u108 108) u123 123),(R Z4950 u90 90)⟩,⟨⟨(R Z701 u110 110),Z6338,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1924,Z3512,(R Z5095 u84 84)⟩,⟨⟨Z976,(R (R Z7484 u52 52) u108 108),Z976,Z976⟩,(R (R Z2344 u110 110) u125 125),Z3862,Z5285⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5544 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1444 u84 84) u90 90),Z2758,(R Z4849 u106 106)⟩,⟨⟨Z522,Z5733,Z522,Z522⟩,Z1724,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4987⟩,⟨⟨Z796,(R Z6646 u52 52),Z796,Z796⟩,Z2030,Z3579,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R Z1074 u69 69),(R (R Z7693 u28 28) u108 108),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u127 (R u107 Z2433 107) 127),(R Z4561 u106 106),(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5598 u106 106),(R u72 Z287 72),(R u72 Z287 72)⟩,(R Z1498 u125 125),(R u56 Z2828 56),Z4887⟩,⟨⟨Z577,(R Z5779 u106 106),Z577,Z577⟩,(R Z1787 u43 43),Z3352,(R Z5017 u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z6846 u28 28) u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u46 Z2137 46),Z3641,(R Z5195 u90 90)⟩,⟨Z1128,Z2507,(R Z4754 u84 84),(R (R Z5376 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 (R u71 Z369 71) 72),Z5636,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,(R Z1575 u63 63),(R u121 Z2962 121),Z4926⟩,⟨⟨Z644,Z5962,Z644,Z644⟩,Z1850,Z3437,(R Z5065 u84 84)⟩,⟨⟨Z897,(R Z7072 u28 28),Z897,Z897⟩,Z2255,Z3803,Z5240⟩,⟨(R u57 Z1239 57),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4786 u90 90),Z5436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5452,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1276 121),Z2608,(R Z4792 u90 90)⟩,⟨⟨(R u1 Z396 1),Z5656,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u127 Z1592 127),(R u57 Z3020 57),Z4932⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6046,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R Z1866 u108 108),Z3470,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7133 u28 28) u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2260,Z3828,Z5251⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5490,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1379,Z2700,(R Z4828 u106 106)⟩,⟨⟨Z456,Z5696,Z456,Z456⟩,Z1657,(R u126 Z3204 126),Z4958⟩,⟨⟨(R u7 Z710 7),(R Z6394 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1957,Z3527,(R Z5108 u84 84)⟩,⟨⟨Z1023,(R Z7520 u52 52),Z1023,Z1023⟩,(R u62 (R u46 Z2356 46) 62),Z3875,Z5294⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5559,(R Z164 u8 8),(R Z164 u8 8)⟩,(R (R Z1470 u30 30) u61 61),(R Z2770 u125 125),(R Z4860 u106 106)⟩,⟨⟨Z546,(R Z5762 u106 106),Z546,Z546⟩,Z1744,(R u126 Z3303 126),Z4996⟩,⟨⟨(R u72 Z801 72),(R Z6702 u52 52),(R u72 Z801 72),(R u72 Z801 72)⟩,Z2067,Z3608,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z1082,(R (R (R Z7764 u28 28) u52 52) u108 108),Z1082,Z1082⟩,Z2463,Z4736,(R Z5346 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5610 u106 106),Z293,Z293⟩,(R u126 Z1541 126),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4906 u84 84)⟩,⟨⟨Z593,Z5819,Z593,Z593⟩,(R (R Z1814 u67 67) u103 103),Z3373,Z5036⟩,⟨⟨Z864,(R Z6891 u28 28),Z864,Z864⟩,Z2151,Z3729,(R Z5206 u90 90)⟩,⟨(R u7 Z1145 7),(R u121 Z2535 121),(R Z4762 u84 84),(R Z5397 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5460,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1282 u90 90),Z2613,Z4800⟩,⟨⟨(R u65 Z421 65),(R Z5667 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4940 u90 90)⟩,⟨⟨Z657,(R Z6226 u52 52),Z657,Z657⟩,Z1902,Z3493,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z943,(R Z7407 u108 108),Z943,Z943⟩,Z2295,Z3833,Z5264⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5514,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1393 u123 123),Z2719,Z4834⟩,⟨⟨Z477,(R Z5711 u106 106),Z477,Z477⟩,(R u65 Z1689 65),(R u127 Z3245 127),Z4972⟩,⟨⟨Z758,(R Z6542 u28 28),Z758,Z758⟩,(R Z1972 u110 110),Z3534,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z1054,(R Z7559 u52 52),Z1054,Z1054⟩,(R u62 (R u46 Z2364 46) 62),(R Z3977 u84 84),Z5305⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5568,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1484,(R u126 Z2807 126),(R Z4864 u106 106)⟩,⟨⟨Z551,(R Z5768 u106 106),Z551,Z551⟩,Z1757,Z3327,Z5005⟩,⟨⟨(R u1 Z814 1),(R Z6796 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2077 u103 103) u120 120),Z3614,(R Z5172 u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z7828 u52 52) u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2472,Z4744,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),(R Z5615 u106 106),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,Z1553,(R u57 Z2941 57),(R Z4913 u84 84)⟩,⟨⟨(R Z598 u108 108),Z5839,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1827,Z3412,Z5043⟩,⟨⟨Z877,(R Z6969 u52 52),Z877,Z877⟩,(R u107 Z2233 107),Z3775,Z5215⟩,⟨Z1193,(R u121 Z2544 121),Z4771,(R Z5406 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5468 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2646,Z4806⟩,⟨⟨(R u65 Z430 65),Z5681,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1638,Z3115,(R Z4945 u90 90)⟩,⟨⟨Z683,Z6318,Z683,Z683⟩,(R (R Z1919 u69 69) u103 103),Z3501,(R Z5089 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z7449 u28 28) u108 108),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2336,Z3859,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5532 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1439,Z2752,Z4842⟩,⟨⟨Z493,Z5725,Z493,Z493⟩,(R u65 Z1698 65),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4983⟩,⟨⟨Z777,(R (R Z6562 u28 28) u52 52),Z777,Z777⟩,(R u7 Z1984 7),Z3568,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z7595 u28 28) u52 52),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2401,(R Z4285 u90 90),(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5590,(R Z268 u8 8),(R Z268 u8 8)⟩,(R Z1495 u125 125),(R Z2821 u120 120),Z4883⟩,⟨⟨Z561,(R Z5774 u106 106),Z561,Z561⟩,(R Z1763 u106 106),Z3339,(R Z5014 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z6829 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u107 Z2125 107) 121),Z3618,(R Z5181 u84 84)⟩,⟨Z1124,(R (R Z2503 u108 108) u110 110),(R Z4751 u84 84),(R Z5368 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u71 Z366 71) 72),Z5632,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,Z1558,(R u121 Z2952 121),(R Z4921 u90 90)⟩,⟨⟨Z631,Z5848,Z631,Z631⟩,(R Z1843 u52 52),Z3422,(R Z5060 u84 84)⟩,⟨⟨Z881,(R Z7007 u52 52),Z881,Z881⟩,(R (R u107 Z2241 107) u123 123),Z3783,Z5231⟩,⟨(R u72 Z1222 72),(R u121 Z2551 121),Z4780,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5482,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1365 u28 28),(R Z2663 u123 123),(R Z4816 u106 106)⟩,⟨⟨Z443,Z5687,Z443,Z443⟩,Z1653,(R Z3123 u108 108),Z4953⟩,⟨⟨(R Z702 u110 110),(R Z6342 u52 52),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u46 Z1926 46),Z3515,(R Z5096 u84 84)⟩,⟨⟨Z982,(R Z7491 u28 28),Z982,Z982⟩,(R (R Z2345 u110 110) u125 125),Z3863,Z5286⟩⟩,⟨⟨⟨Z141,(R Z5545 u106 106),Z141,Z141⟩,(R Z1445 u84 84),Z2761,Z4852⟩,⟨⟨(R u107 Z523 107),Z5734,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1726,(R u127 (R u126 Z3291 126) 127),Z4991⟩,⟨⟨Z797,Z6678,Z797,Z797⟩,(R u56 Z2036 56),Z3589,(R Z5140 u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z7695 u28 28) u52 52),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u127 (R u107 Z2439 107) 127),(R Z4563 u106 106),(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z5600,(R u72 Z288 72),(R u72 Z288 72)⟩,(R Z1499 u125 125),(R u56 Z2829 56),Z4892⟩,⟨⟨Z578,(R Z5781 u106 106),Z578,Z578⟩,(R Z1790 u43 43),Z3353,(R Z5019 u106 106)⟩,⟨⟨(R u65 Z853 65),(R Z6854 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u46 Z2141 46),Z3642,(R (R Z5198 u90 90) u106 106)⟩,⟨(R u7 Z1132 7),(R u57 Z2509 57),(R Z4755 u84 84),(R (R Z5377 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 (R u71 Z370 71) 72),Z5639,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,(R Z1578 u63 63),(R u121 Z2963 121),(R Z4927 u106 106)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5966,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z1851,Z3441,(R Z5066 u84 84)⟩,⟨⟨Z909,(R Z7080 u52 52),Z909,Z909⟩,Z2256,Z3805,Z5241⟩,⟨(R u57 Z1242 57),(R (R Z2585 u54 54) u58 58),(R Z4787 u90 90),Z5437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5454 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1277 121),Z2610,(R Z4793 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5664 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1600 u79 79) u87 87),(R u57 Z3022 57),Z4933⟩,⟨⟨Z652,(R Z6062 u28 28),Z652,Z652⟩,(R Z1870 u108 108),Z3471,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z917,(R Z7143 u52 52),Z917,Z917⟩,Z2261,Z3829,Z5256⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5492,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1389 u123 123),(R (R Z2714 u84 84) u120 120),Z4831⟩,⟨⟨Z459,Z5700,Z459,Z459⟩,Z1658,(R u126 Z3206 126),Z4959⟩,⟨⟨(R u7 Z713 7),(R Z6442 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1960,Z3528,(R Z5109 u84 84)⟩,⟨⟨Z1032,(R (R Z7527 u28 28) u108 108),Z1032,Z1032⟩,(R u62 (R u46 Z2358 46) 62),Z3881,Z5296⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5562,(R u72 Z178 72),(R u72 Z178 72)⟩,(R (R Z1472 u30 30) u61 61),(R Z2771 u125 125),(R Z4861 u106 106)⟩,⟨⟨Z547,(R Z5763 u106 106),Z547,Z547⟩,Z1750,(R u126 Z3306 126),Z5000⟩,⟨⟨(R u72 Z802 72),(R Z6738 u28 28),(R u72 Z802 72),(R u72 Z802 72)⟩,(R u72 Z2069 72),Z3609,(R (R Z5153 u84 84) u106 106)⟩,⟨⟨Z1088,(R Z7801 u52 52),Z1088,Z1088⟩,(R u46 Z2465 46),Z4738,(R Z5348 u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5611 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u126 Z1542 126),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4908 u84 84)⟩,⟨⟨(R Z594 u108 108),Z5821,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1818,Z3375,Z5037⟩,⟨⟨Z873,(R Z6922 u28 28),Z873,Z873⟩,(R u46 Z2154 46),Z3756,Z5209⟩,⟨(R u7 Z1146 7),(R u121 Z2538 121),(R Z4764 u84 84),(R Z5398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5465 u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2635 u52 52),Z4801⟩,⟨⟨(R u65 Z422 65),(R Z5668 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4941 u90 90)⟩,⟨⟨Z663,(R Z6254 u28 28),Z663,Z663⟩,Z1903,Z3495,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨Z958,(R Z7409 u52 52),Z958,Z958⟩,(R u46 Z2300 46),Z3835,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5522 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1426,(R (R Z2740 u54 54) u61 61),Z4838⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5712 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u65 Z1692 65),(R u127 Z3246 127),Z4975⟩,⟨⟨Z770,(R Z6546 u28 28),Z770,Z770⟩,(R Z1974 u110 110),Z3563,(R Z5120 u84 84)⟩,⟨⟨Z1056,(R Z7578 u28 28),Z1056,Z1056⟩,(R u62 (R u46 Z2365 46) 62),(R Z3979 u84 84),(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5570,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1485,(R u126 Z2815 126),(R Z4866 u106 106)⟩,⟨⟨Z553,(R Z5769 u106 106),Z553,Z553⟩,(R Z1759 u106 106),Z3333,Z5006⟩,⟨⟨(R u1 Z817 1),(R Z6804 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2105 u43 43),Z3615,(R Z5174 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z2479 u64 64),Z4745,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u72 (R u71 Z363 71) 72),Z5625,(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,Z1554,(R u57 Z2946 57),(R Z4914 u84 84)⟩,⟨⟨Z599,Z5841,Z599,Z599⟩,Z1831,Z3413,Z5049⟩,⟨⟨Z878,(R Z6980 u52 52),Z878,Z878⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3776,(R Z5225 u106 106)⟩,⟨(R u56 Z1195 56),(R u121 Z2547 121),(R Z4774 u106 106),(R Z5410 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5469 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1341,Z2651,Z4807⟩,⟨⟨(R u65 Z431 65),Z5682,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1643,(R (R Z3118 u108 108) u123 123),(R Z4946 u90 90)⟩,⟨⟨Z686,Z6330,Z686,Z686⟩,(R (R Z1920 u69 69) u103 103),Z3509,(R Z5091 u84 84)⟩,⟨⟨Z971,(R Z7459 u52 52),Z971,Z971⟩,Z2339,Z3860,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5535,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1441 u84 84) u90 90),Z2755,Z4844⟩,⟨⟨(R Z515 u43 43),Z5727,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u65 Z1704 65),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z4984⟩,⟨⟨(R Z780 u8 8),(R Z6594 u52 52),(R Z780 u8 8),(R Z780 u8 8)⟩,(R u7 Z1987 7),Z3570,(R Z5130 u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z7603 u52 52),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u107 Z2428 107),Z4341,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5591,(R Z269 u8 8),(R Z269 u8 8)⟩,(R Z1496 u125 125),Z2825,Z4884⟩,⟨⟨(R Z572 u28 28),(R Z5775 u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1764 u106 106),Z3341,(R Z5015 u106 106)⟩,⟨⟨(R u65 Z847 65),(R Z6837 u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2126 121),Z3619,(R Z5185 u84 84)⟩,⟨Z1126,(R Z2504 u110 110),(R (R Z4752 u84 84) u90 90),(R (R Z5374 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 (R u71 Z367 71) 72),Z5633,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,Z1559,(R u121 Z2953 121),Z4922⟩,⟨⟨Z632,Z5855,Z632,Z632⟩,Z1847,Z3424,(R Z5062 u84 84)⟩,⟨⟨Z882,(R Z7043 u28 28),Z882,Z882⟩,Z2253,Z3789,(R Z5237 u106 106)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z2560,Z4782,(R Z5433 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5484,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1370,(R Z2665 u123 123),Z4819⟩,⟨⟨Z446,Z5688,Z446,Z446⟩,Z1654,(R u126 Z3200 126),Z4954⟩,⟨⟨(R Z703 u110 110),(R Z6362 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u46 Z1935 46),Z3521,(R Z5097 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7499 u52 52),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R (R Z2346 u110 110) u125 125),Z3864,Z5288⟩⟩,⟨⟨⟨Z161,(R Z5546 u106 106),Z161,Z161⟩,(R (R Z1446 u84 84) u90 90),(R Z2766 u125 125),Z4854⟩,⟨⟨(R u107 Z529 107),Z5736,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1729,(R u127 (R u126 Z3293 126) 127),(R Z4992 u106 106)⟩,⟨⟨(R u72 Z798 72),(R Z6682 u52 52),(R u72 Z798 72),(R u72 Z798 72)⟩,(R u56 Z2042 56),Z3591,(R Z5141 u84 84)⟩,⟨⟨Z1076,(R Z7703 u52 52),Z1076,Z1076⟩,Z2454,Z4657,(R (R Z5342 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5601,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u126 Z1530 126),(R u127 Z2862 127),Z4896⟩,⟨⟨Z580,(R Z5784 u106 106),Z580,Z580⟩,(R u107 Z1793 107),Z3355,Z5029⟩,⟨⟨(R u65 Z854 65),(R Z6861 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u46 Z2143 46),Z3656,(R Z5200 u90 90)⟩,⟨(R u7 Z1135 7),(R u57 Z2512 57),(R Z4757 u84 84),(R (R Z5378 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u72 Z386 72),Z5645,(R u72 Z386 72),(R u72 Z386 72)⟩,Z1580,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4929⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5970,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z1854,Z3446,(R Z5069 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7084,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2257,Z3806,Z5243⟩,⟨(R u57 Z1245 57),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4788 u90 90),(R Z5444 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18321 ok18321)
