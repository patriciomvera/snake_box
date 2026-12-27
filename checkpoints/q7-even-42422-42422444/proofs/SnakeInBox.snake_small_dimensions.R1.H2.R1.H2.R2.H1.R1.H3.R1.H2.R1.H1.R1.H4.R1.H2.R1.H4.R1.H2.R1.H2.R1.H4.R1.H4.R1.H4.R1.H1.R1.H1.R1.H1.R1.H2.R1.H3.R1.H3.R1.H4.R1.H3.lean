import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s36401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 101166479114282) (lf 57349)) (node (lf 10625756950164884619280) (lf 112160387203096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172896167502018) (lf 8412697192288196706376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 828747003226963980) (lf 15101305041) (lf 15101305041))) (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 14227767348) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1103492969447112726) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 828750302298767380) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 12214951990) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 954857684640104492) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728595) (lf 5903588682303826657288) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8781397859094644441110) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 1116992772475125814) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 1035947767908483124) (lf 12819325087) (lf 12819325087)) (node (lf 121510733373595) (lf 747672311913824264) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 7231862355198526914592) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335429) (lf 3260743) (lf 104465953521726) (lf 1335429)) (node (lf 12013854883) (lf 819738698689445912) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 8486529206778466173004) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 6272640659568023879692) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 109963645616186) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 855774097408770084) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911023) (lf 8191102047635353419796) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 9150422824656682041388) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879316) (lf 828743704423596040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307144808) (lf 7674737329858134196246) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 6789122479188201341064) (lf 1117002667811340360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819308721) (lf 8043699250522946633782) (lf 12819308721) (lf 12819308721)) (node (lf 794717) (lf 101164197412872) (lf 794717) (lf 794717)) (node (lf 3277083) (lf 882793494874718240) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 7453376422963449479230) (lf 4630585349)) (node (lf 1368103) (lf 8043681219631762702360) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9371972933313251541088) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616135) (lf 101164465848332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385055) (lf 112159246352395) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 116561923440716) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1103489672657010736) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7305793440084505690132) (lf 974931) (lf 974931))) (node (node (lf 117108257235077) (lf 102263909990452) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 918834384642424884) (lf 16711622809) (lf 16711622809)) (node (lf 1630359) (lf 8781325793804024987656) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529118) (lf 7010483408616565243930) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111373) (lf 1117009264881107028) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 9372062982216054931510) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 7674755336560062316552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 101166076461092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 8781587036667273412678) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 11543150636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 134702523580428) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 828744804740546580) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 981868290710913048) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 136354072559706) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 1103503967650562116) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 6272586621870053474326) (lf 1859795) (lf 1859795))) (node (node (lf 100615985504407) (lf 837769590141796363) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844221082) (lf 1117002666804314164) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1646745) (lf 7453205256490795139080) (lf 1646745) (lf 1646745)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1117015860944044043) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 8412724206189379584058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587343) (lf 7453151215494289850380) (lf 17114587343) (lf 17114587343)) (node (lf 3260721) (lf 909828290939273254) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 882806693846089776) (lf 548869)) (node (lf 15100813465) (lf 125354526933016) (lf 15100813465) (lf 15100813465)) (node (lf 8412670172895966150788) (lf 9150593976835685220424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 6272613637970259607564) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 900799099506311300) (lf 3359091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 15435874356) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 1103512760656707606) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 7453205263087864905748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940553) (lf 13422911560) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1116987273641361452) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 828739306377019400) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 7305703369191469744150) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349911) (lf 981886979388424203) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325175) (lf 1117015860944044084) (lf 17114325175) (lf 17114325175)) (node (lf 999920078253867210) (lf 7674611221371986198536) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 7305658338692754096160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3162443) (lf 107764488405060) (lf 1597575)) (node (lf 8338730055520019054755) (lf 981868287690702872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8265123246295321624660) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162274341) (lf 828755799320117260) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1103503965503078436) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 7231916391796985692180) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 17046790270) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9150503889449974857772) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 7453151213295266594824) (lf 14295916693) (lf 14295916693)) (node (lf 1007707) (lf 7674755344256643710998) (lf 1007707) (lf 1007707))) (node (node (lf 6107389979) (lf 981896878281670732) (lf 6107389979) (lf 6107389979)) (node (lf 12685090977) (lf 9150503894947532996662) (lf 12685090977) (lf 12685090977)) (node (lf 15101305051) (lf 8191210127429340741640) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 8781541979780278698016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 8191246189211708604484) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 9150485864056349065240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 1103472077786349576) (lf 13490512009) (lf 13490512009)) (node (lf 108203214782563847118798886) (lf 7674728317161321299980) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187979) (lf 10200743947) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 134701986414640) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 7453376399873705295892) (lf 1007667) (lf 1007667))) (node (node (lf 954846693886673028) (lf 116557292929076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 1035927976698888244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14966907031) (lf 7305604282303086018568) (lf 14966907031) (lf 14966907031)) (node (lf 140204310388927) (lf 6125057707475405668378) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1279072873855795212) (lf 1144030862913814612) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 13624729795) (lf 8412616119798322495546) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 1071931485487693832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 7453376408669798318116) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3490145) (lf 8191291228506517274698) (lf 188423)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 1103503963892465676) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 675621314945531924) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 1008889885857349643) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 1103492972668338246) (lf 15101206735) (lf 15101206735)) (node (lf 991349) (lf 7305631311597431685142) (lf 991349) (lf 991349))) (node (node (lf 10671546515) (lf 918834388870463542) (lf 10671546515) (lf 10671546515)) (node (lf 1548475) (lf 1008918473160097844) (lf 1548475) (lf 1548475)) (node (lf 15101141145) (lf 8781370829800298774536) (lf 15101141145) (lf 15101141145)) (node (lf 3383707) (lf 999900282681540634) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1117018061242564708) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 8043699260418551283784) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 1071957877524906022) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7305766433879904206896) (lf 548875)) (node (lf 2617548835) (lf 774702702281457688) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8412670172889455689804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 7305631306099873546252) (lf 1876195) (lf 1876195))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 109963377180726) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1103478676466827296) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 6272631656766815633428) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7674638256168252833928) (lf 14630871130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512780695877238806) (lf 7822239236948668891180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794259) (lf 7674476113383164837896) (lf 1794259) (lf 1794259)) (node (lf 17114783927) (lf 1071957876451164182) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 1116994970222805003) (lf 12416393367) (lf 12416393367)) (node (lf 105015911309471) (lf 1144040757645852724) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 7305703361494888349704) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 7305703374689027883040) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3342667) (lf 108864000032838) (lf 1335443)) (node (lf 125905692565667) (lf 1143997876691959832) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 8412724220483030745172) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076771388835266596) (lf 7010555458514021908492) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 112163608428616) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 16040730801) (lf 882806691967041556) (lf 16040730801) (lf 16040730801))) (node (node (lf 1220629) (lf 837764092583575563) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9371900847131911159852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 5682272789415183171592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 936831192845123606) (lf 893021) (lf 893021))) (node (node (lf 120409073868947) (lf 1117004865827602443) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466222612640) (lf 8412670160794827784246) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101305037) (lf 7674728314962298044424) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 828755800930730020) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 936856481612562500) (lf 10000343173)) (node (lf 127005875364007) (lf 8043735262827291246616) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 1103486371437723656) (lf 14027399305) (lf 14027399305)) (node (lf 135805726941383) (lf 891789699013197836) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 83572212269080) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 16443179112) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 8781541973183208931348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 30238247673875) (lf 119856096297012) (lf 30238247673875) (lf 30238247673875)) (node (lf 105016045559963) (lf 918836583665713204) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843413) (lf 6051252706886319079432) (lf 1843413) (lf 1843413)) (node (lf 140204243140798) (lf 7010501423015074758682) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846491) (lf 1026940571136852058) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 8043699252721969889338) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 6051198665889813790732) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 8781541981979301953572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 125355869110316) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 101165002874900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878251) (lf 6272586620770541846548) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731785) (lf 1143997877296545816) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (node (lf 15101206733) (lf 134703462809670) (lf 15101206733) (lf 15101206733)) (node (lf 2040053) (lf 6272631657866327261206) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 981884780365135883) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 981901273039798324) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 882790196339834906) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 1144050653854679160) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 9371864833728054919240) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457250336) (lf 7453160222693544607756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 7674737338654227218470) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 891809490222497840) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 7822194189957278826520) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 8265123241897275113548) (lf 13490512067) (lf 13490512067)) (node (lf 15504007363) (lf 7010501415318493364236) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 125356540198966) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1103503965234642976) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958095) (lf 8191093040436098662420) (lf 1958095) (lf 1958095))) (node (node (lf 1812127763) (lf 15301959780) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 9371765739143089799212) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 5682263782215928414216) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7674728322658879438870) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 954873081225707592) (lf 12416393365) (lf 12416393365)) (node (lf 9371806279240076607646) (lf 7822257256844736544822) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 882806691161735176) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 101165808025632) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3211601) (lf 114361558171728) (lf 1089541)) (node (lf 1026915284114751620) (lf 7527109335172172431384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 9372062998708729348180) (lf 57729259970569) (lf 57729259970569)) (node (lf 134155788370084) (lf 882806691430170636) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 253969) (lf 83571943604235) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1103478677137915946) (lf 7449731143) (lf 7449731143)) (node (lf 15973613744) (lf 101165002719252) (lf 15973613744) (lf 15973613744))) (node (node (lf 46732801155093) (lf 100064618266676) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 7305586267904576503816) (lf 1827015) (lf 1827015)) (node (lf 1810621) (lf 1071939182069088278) (lf 1810621) (lf 1810621))) (node (node (lf 981886983751221386) (lf 1026937272333533268) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 7453376393276635529224) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 8191264204709729747014) (lf 11074117765)) (node (lf 1035927981531652230) (lf 9371900836136794882072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 134699302060040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846534) (lf 1071933684510949388) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 918817895927611416) (lf 1302663) (lf 1302663)) (node (lf 167129056133136) (lf 139652204838996) (lf 167129056133136) (lf 167129056133136)) (node (lf 101553310987325458780586000) (lf 134702925938750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 999880488116797460) (lf 2007219) (lf 2007219))) (node (node (lf 10256632912558071889926) (lf 136348502523956) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911276699) (lf 1116994970222805044) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843401) (lf 828750301493461000) (lf 1843401) (lf 1843401)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1026943869403299936) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 8412670162993851039802) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587355) (lf 828743704692031500) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 12214255668) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1103469879702585366) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973761194) (lf 7305604288900155785236) (lf 15973761194) (lf 15973761194))) (node (node (lf 5436088337) (lf 425995) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 819749693805723692) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 134705073422430) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 8191093041535610290198) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 1026920777309929483) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732696719070564040734) (lf 1117009263874179124) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 104576584816600607743361050) (lf 7305658325498614562824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 8781541976481743814682) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 10200973336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 8486457146985404858440) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212065) (lf 6051225687487578062860) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 7305703380186586021930) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7453376411968333201450) (lf 90117)) (node (lf 10805829785) (lf 116558433779736) (lf 10805829785) (lf 10805829785)) (node (lf 7822338331541218279556) (lf 9150566955237920948296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304993) (lf 7010456379322219577356) (lf 15101304993) (lf 15101304993))) (node (node (lf 9740205143287027277830) (lf 3309935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403915789) (lf 14630469684) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1103496267982045206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 7010483405318030360596) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 12483387450) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 981879282806980652) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107603027) (lf 6124949611188743929864) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7305676347593705472022) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462613) (lf 918836583665713163) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325179) (lf 1117012562409111604) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 6494019600652427411464) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7305649331493499338784) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3293511) (lf 891820490707484740) (lf 1597573)) (node (lf 15235080355) (lf 900803493190074392) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 9150611993433217990732) (lf 15503843527) (lf 15503843527)) (node (lf 59930162520133) (lf 828753600296828940) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5167751181) (lf 3391869) (lf 5167751181) (lf 5167751181)) (node (lf 846771849111306380) (lf 112162668904506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 1103489671851704356) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 747678908983590932) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 16643981323) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 9371783753541599313964) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726246480931749908) (lf 7010429355525432049672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130745) (lf 8191246163922941165590) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1144024265575612488) (lf 1269787) (lf 1269787)) (node (lf 12819308705) (lf 8265060179407863906358) (lf 12819308705) (lf 12819308705)) (node (lf 6241820749) (lf 7231979435594699227144) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 7453376406470775062560) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 7674737351848366751806) (lf 1409392645)) (node (lf 56628540137507) (lf 8265042148516679974936) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514274869385) (lf 1103463281693196296) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616103) (lf 7231979437793722482700) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 116557292929035) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 119860458373196) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1103490772168654896) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 7453367392674450538516) (lf 974899) (lf 974899))) (node (node (lf 83572884127876) (lf 109960223064116) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858475160) (lf 954863182198259764) (lf 136351858475160) (lf 136351858475160)) (node (lf 2023575) (lf 5903651732698609958920) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529086) (lf 7231844337501482516506) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214764557) (lf 1117009263874179083) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 7822320309438543102010) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932668928030) (lf 909801898499457032) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 7674701308757696561188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 999907975907491910) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 100067101294636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 1103489670241091596) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 7305586274501646270484) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 981868287690473483) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 139652607492186) (lf 1450157) (lf 1450157)) (node (lf 123709085573325) (lf 107759992111172) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 828747003898052630) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 837769595577647158) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844155546) (lf 1144024264971190324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2039961) (lf 7674566185375712411656) (lf 2039961) (lf 2039961)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 1144037459983581280) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 7674512144379207122956) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 936849888703545382) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3309887) (lf 891813893100847152) (lf 548871)) (node (lf 15100813457) (lf 126454038577176) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172896167501956) (lf 9371954905720602493000) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 6493974566855176880140) (lf 1859683) (lf 1859683))) (node (node (lf 900803497552822404) (lf 3391859) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 16643981364) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 1103489671180615706) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438291503) (lf 7674566191972782178324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879587985) (lf 13691347020) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1144008871808237612) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 7231754255613330292744) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7453277321781414592534) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780631) (lf 981886982677020730) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 1144037459110920244) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867162) (lf 828759097586614280) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 747685506053357600) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3195211) (lf 1071964475802632260) (lf 1204363)) (node (lf 1351717) (lf 1026904284635496472) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8412697198885266473044) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280644) (lf 7305676342096147333132) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 134701181108260) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 7305703368091958116372) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 94561490010123) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8043735273822407524396) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 7674512142180183867400) (lf 14832804037) (lf 14832804037)) (node (lf 1007675) (lf 8191264178321450680342) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 1008918476045942860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685025441) (lf 9371864823832450269238) (lf 12685025441) (lf 12685025441)) (node (lf 14832853205) (lf 855758702970912776) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 936836690403262496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 891820485338775620) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 9371846792941266337816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399365) (lf 1103473177297993736) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 882782499758440460) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 10201686040) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 116553870114827) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909018) (lf 1116992771199516724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577716375) (lf 7453178234893030866952) (lf 16577716375) (lf 16577716375)) (node (lf 140203773386943) (lf 6272631660065350516762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279072873453092876) (lf 1008926169741606923) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14161600707) (lf 9150485882748046737466) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862875) (lf 5534689831825006821388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 7674737337554715590692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698520779) (lf 1103472078591655956) (lf 14698520779) (lf 14698520779)) (node (lf 1621353597059760200) (lf 8781325800401094754324) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2214731789) (lf 1026904286984699928) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 1103496271203270726) (lf 123709085556937) (lf 123709085556937)) (node (lf 958565) (lf 7674566193072293806102) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 954863185621057590) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 1035940071326974004) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867118911640) (lf 6493992579054663139336) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3178761) (lf 101165405372442) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1144039659006836836) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8265060189303468556360) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332555735073) (lf 5682272791614206427148) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473717) (lf 855775195645329446) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 882802290967740464) (lf 286739)) (node (lf 2885984291) (lf 6715389545532692463640) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 8486457149184428113996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 720652913172807692) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 116560447045686) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 134702523744288) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584176538181550126) (lf 6493992585651732906004) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 8043600165833586163756) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 8190984947447971807240) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 7305766419586253045782) (lf 2023655) (lf 2023655))) (node (node (lf 10805780629) (lf 1116994971498381370) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866551) (lf 1144050653250650164) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810525) (lf 7674638242969750470664) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 792721502327144480) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1071965575314260038) (lf 1597587)) (node (lf 125905692565637) (lf 7822239225953552613400) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 8486529211176512684116) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304034852) (lf 7305703363693911605260) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 101166210834470) (lf 6375989323) (lf 6375989323)) (node (lf 1949904) (lf 891813891221798932) (lf 1949904) (lf 1949904))) (node (node (lf 5704425491) (lf 900814492534374444) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 8265123224305089069100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 5903633718300100444168) (lf 1827027) (lf 1827027)) (node (lf 1711434936395595868) (lf 8781587010278994346006) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 837756402512576650) (lf 1117004867103031372) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 104466222547104) (lf 9150539923744552026166) (lf 104466222547104) (lf 104466222547104)) (node (lf 14832804045) (lf 8191237149027105013768) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 7010528450110397169700) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 999906876395864132) (lf 11074084997)) (node (lf 819750800901554310) (lf 8412670144302153367576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 1103489669972656136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 135805726941351) (lf 8781541968785162420236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 819738704125280280) (lf 1302667) (lf 1302667)) (node (lf 1369121227842879504) (lf 125358553464916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750412361) (lf 1103489673596534846) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 7674755343157132083220) (lf 2023669) (lf 2023669))) (node (node (lf 30238650343447) (lf 123154631229492) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648939) (lf 954865381221548084) (lf 103916399648939) (lf 103916399648939)) (node (lf 1745097) (lf 6125039683181291503624) (lf 1745097) (lf 1745097)) (node (lf 140203706269886) (lf 7305649328194964455450) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846487) (lf 1117012562409111563) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 8486421110491804434490) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 6124985642184786214924) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 8191291207615796346916) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 126455380754476) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 828747003763834900) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473609) (lf 1143997877564981272) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1103512763877933126) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 7305649325995941199894) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 981884783653765174) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705583) (lf 1008922871206674484) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 828753600028393480) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 7453376403172240179226) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 1144050653250650123) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 8043735289215570313288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401323032608) (lf 7674521151578461880332) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408183) (lf 891803992664358950) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 936845486496284720) (lf 1106053)) (node (lf 12013838499) (lf 8043555118842196099096) (lf 12013838499) (lf 12013838499)) (node (lf 13893181639) (lf 8412697194487219961932) (lf 13893181639) (lf 13893181639)) (node (lf 15504007331) (lf 7305649320498383061004) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 126456051843126) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 134700912672800) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 8781388850795878055956) (lf 1958063) (lf 1958063))) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 7379535393577343860780) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 882787997316579350) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805780617) (lf 981894678989979720) (lf 10805780617) (lf 10805780617)) (node (lf 12819341497) (lf 8412553067204515938358) (lf 12819341497) (lf 12819341497)) (node (lf 761947) (lf 891813890416492552) (lf 761947) (lf 761947)) (node (lf 3490073) (lf 7305766425083811184672) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3244369) (lf 130854232637544) (lf 872488965)) (node (lf 125355399856260) (lf 8412553050711841521688) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874249) (lf 8412724223781565628506) (lf 57729796874249) (lf 57729796874249)) (node (lf 1099004218327990436) (lf 891813890684928012) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385041) (lf 9060122635) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1103490771766001706) (lf 7449862223) (lf 7449862223)) (node (lf 1704112) (lf 7305766418486741418004) (lf 1704112) (lf 1704112))) (node (node (lf 5704425477) (lf 100059182432267) (lf 5704425477) (lf 5704425477)) (node (lf 12416639129) (lf 9150611975841031946284) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 7674521149379438624776) (lf 2023647) (lf 2023647)) (node (lf 16376365244) (lf 6125039693076896153626) (lf 16376365244) (lf 16376365244))) (node (node (lf 8043618172539877081226) (lf 1026937269984591883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 8412724203990356328502) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 7674737322161552801800) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 792723701350400036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 909835983359918150) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8412697165899917639704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 1103463281961631756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846502) (lf 5682272796012252938260) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 954846692946640920) (lf 1433735) (lf 1433735)) (node (lf 167129056116752) (lf 123159932829786) (lf 167129056116752) (lf 167129056116752)) (node (lf 12396576851988690042896) (lf 1103490773510832196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 1071938082557460500) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923078) (lf 136347495333899) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911211163) (lf 1144016568389681204) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040033) (lf 7010483398720960593928) (lf 2040033) (lf 2040033)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1026943869671735392) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 9150539925943575281722) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070879) (lf 7010429357724455305228) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 855785095410728998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 12482723892) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 1103472078725873686) (lf 51132727140421) (lf 51132727140421)) (node (lf 15973564586) (lf 7453178241490100633620) (lf 15973564586) (lf 15973564586))) (node (node (lf 5436219409) (lf 1138740) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 837764092583641132) (lf 12550824099) (lf 12550824099)) (node (lf 14027399313) (lf 5460866824533992112136) (lf 14027399313) (lf 14027399313)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261025489527685140) (lf 1026920779927552054) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 96114251522628260181950494) (lf 1144030862041055284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610379350219) (lf 7453232278088559411208) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 936833391868379162) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321425) (lf 6125012663782550487052) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 792726999885283370) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 7674737340853250474026) (lf 155653)) (node (lf 15100813471) (lf 119856968712216) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 9371927884122838220872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 7231817308207136849932) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 684626317392527492) (lf 3342703) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292772) (lf 15033172020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939107644646129676) (lf 1103503964563554326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 7231844334202947633172) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (node (lf 11363716796102272647188) (lf 1026915279751774252) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704933443) (lf 6272523563778688778248) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 7453250300183650320406) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893333) (lf 954865381221548043) (lf 10268893333) (lf 10268893333)) (node (lf 12819292335) (lf 1144034160575987764) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 7305676339897124077576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8781388857392947822624) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3342663) (lf 909834889216999492) (lf 1204359)) (node (lf 12013887651) (lf 918817891967991832) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 9371981929517390020684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930430971941) (lf 7453232280287582666764) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 116560715481146) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1103490771363348516) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718383) (lf 6494019607249497178132) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 16644137080) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 8043681230626878980140) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262509764628) (lf 7231790284410349322248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905708437688) (lf 891795196571336726) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3959644179) (lf 954875280248963148) (lf 3959644179) (lf 3959644179)) (node (lf 12819243169) (lf 8412634131997808754742) (lf 12819243169) (lf 12819243169)) (node (lf 761941) (lf 7305766411889671651336) (lf 761941) (lf 761941)) (node (lf 3326235) (lf 7674737335355692335136) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 891817186803892286) (lf 2483134469)) (node (lf 56628540203047) (lf 8412616101106624823320) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 1103464381204840456) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 7305766414088694906892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647215) (lf 123154362793995) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 123158993305676) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1103496269726875696) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 7674728321559367811092) (lf 1007715) (lf 1007715))) (node (node (lf 954846693886673028) (lf 109955995041803) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 1008906378532012084) (lf 1531963) (lf 1531963)) (node (lf 14967005383) (lf 828747002958528520) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902398014) (lf 7305631313796454940698) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164982626674442252) (lf 1117009265149542484) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 14161584323) (lf 8043681238323460374586) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382577569822) (lf 936823496263729160) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 8191210142822503530532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8781650087062056714310) (lf 1105927)) (node (lf 10994520702000933650442) (lf 102266124582956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 1103490769752735756) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498697) (lf 7674521155976508391444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574581133446) (lf 981868290979348504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 125359358771296) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 134703328591940) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 7305604289999667413014) (lf 1728691) (lf 1728691))) (node (node (lf 12282175639) (lf 900819990092513334) (lf 12282175639) (lf 12282175639)) (node (lf 846779546229620890) (lf 954875276826345524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101239497) (lf 8191075019440519381000) (lf 15101239497) (lf 15101239497)) (node (lf 3514795) (lf 855785094605422618) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1035953267681312868) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943859833552900) (lf 9371981919621785370682) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9371954918371161129118) (lf 8191020978444014092300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 999900283486847014) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3326271) (lf 936849889374634032) (lf 155659)) (node (lf 1008894837821472912) (lf 136349643374616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630151028807) (lf 9150611991234194735176) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 7010483400919983849484) (lf 6913040483) (lf 6913040483))) (node (node (lf 900803498022609030) (lf 3252619) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 17046683700) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1103490770692259866) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493358686254) (lf 8191075026037589147668) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14027071633) (lf 14228185172) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 6863008545114027376684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 7305541231908302716936) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 936849887629803542) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462601) (lf 1008908580441292858) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 1117018059967332404) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253801626) (lf 7010555456314998652936) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 7305676353091263610912) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3244363) (lf 909835988728627270) (lf 1335435)) (node (lf 55528894341157) (lf 1035911484024455192) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 9150566961834990714964) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280612) (lf 765688909446594572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 136351925076026) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1103512761596231716) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 792714905257377812) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 94567328546860) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 8412670155297269645356) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803989) (lf 8191020976244990836744) (lf 14832803989) (lf 14832803989)) (node (lf 1007725) (lf 909809595080851478) (lf 1007725) (lf 1007725))) (node (node (lf 120407194820755) (lf 1026932874287022156) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416589985) (lf 8043735279319965663286) (lf 12416589985) (lf 12416589985)) (node (lf 14832853197) (lf 7305793433487435923464) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 6272640672762163413028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8781541999571487998020) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 7822338305145354944536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 1103478674856214536) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526567) (lf 7453376395475658784780) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 774702707851493400) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 139651667968076) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 134703463465030) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 8191246162823429537812) (lf 811059) (lf 811059))) (node (node (lf 116558434312324) (lf 116557561364532) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957843482) (lf 1144014369366392884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577519767) (lf 7674539163777948139528) (lf 16577519767) (lf 16577519767)) (node (lf 140204243271902) (lf 6493992588950267789338) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1279072873855746060) (lf 1008926172627337306) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 14161633475) (lf 9371846811632964010042) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 5682263784414951669772) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 8191246171619522560036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3539297) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 119858310889516) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 1103475377126588436) (lf 14698537163) (lf 14698537163)) (node (lf 1621361843598295112) (lf 5903651739295679725588) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 3288473613) (lf 1035911486239457304) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 1103503967784779846) (lf 14027432137) (lf 14027432137)) (node (lf 958549) (lf 720658410730946582) (lf 958549) (lf 958549))) (node (node (lf 12282224791) (lf 954863182198259723) (lf 12282224791) (lf 12282224791)) (node (lf 1548461) (lf 1117004865827602484) (lf 1548461) (lf 1548461)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7305793443383040573466) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 8486421118188385828936) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457348688) (lf 7231799293808627335180) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506485) (lf 7305793449980110340134) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 7453376415266868084784) (lf 548883)) (node (lf 2886000675) (lf 6862963498122637312024) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 9150539935839179931724) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 6272631652368769122316) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 119858981978166) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1103489671583268896) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 828752501322055700) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 15033171979) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 630578721601978376) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 7305793441184017317910) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 1144016568389681163) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833775) (lf 7379535399074901999670) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321755) (lf 792708308187611144) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 855785095008075808) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3490125) (lf 936859785516154954) (lf 1597603)) (node (lf 94569074278532) (lf 8043600154838469885976) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 9150611997831264501844) (lf 57729796874309) (lf 57729796874309)) (node (lf 125909316706469) (lf 792710507210866700) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828891648401546) (lf 3441023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468971) (lf 119860189937736) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1103489671985922086) (lf 7449731147) (lf 7449731147)) (node (lf 1949872) (lf 936849887495585812) (lf 1949872) (lf 1949872))) (node (node (lf 3556974613) (lf 1116987273641295883) (lf 3556974613) (lf 3556974613)) (node (lf 9076626847213796245654) (lf 8412697176895033917484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 828744803935240200) (lf 1728711) (lf 1728711)) (node (lf 2007261) (lf 999881587628425238) (lf 2007261) (lf 2007261))) (node (node (lf 981871590588432522) (lf 981901276328181844) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 104465954111648) (lf 9371900852629469298742) (lf 104465954111648) (lf 104465954111648)) (node (lf 1008927827197329612) (lf 882780300735184904) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277089) (lf 765702103586127908) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 1071964470836527172) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8486457120597125791768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 909804097522712588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 819738698689216523) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 126458065109076) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 1103490773108179006) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 909808495569223700) (lf 2007267) (lf 2007267))) (node (node (lf 84022336846697872777953286) (lf 125351036878859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399583387) (lf 981886979388424244) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040021) (lf 6272613635771236352008) (lf 2040021) (lf 2040021)) (node (lf 3187075) (lf 738675008263716890) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715075) (lf 9150503897146556252218) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202833862815) (lf 6272559594774731063308) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 936838889426518052) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 136350985551916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1103496267847827476) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 7010456383720266088468) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957257) (lf 11543863340) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 139653412798566) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 1103496271471706186) (lf 14027432081) (lf 14027432081)) (node (lf 2007253) (lf 7453223278585886048278) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 1008906378532012043) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 1026937269984591924) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961242) (lf 7010510420318724866056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 7674737332057157451802) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 1144050654123114616) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321437) (lf 675616916899020812) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 936839988938145830) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 936853188446388286) (lf 1138821)) (node (lf 15235063971) (lf 9150359763266782461976) (lf 15235063971) (lf 15235063971)) (node (lf 15503794375) (lf 8412724216084984234060) (lf 15503794375) (lf 15503794375)) (node (lf 1859779) (lf 738667311682322444) (lf 1859779) (lf 1859779))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 136351656640566) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769924) (lf 134702523777060) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114718439) (lf 828753600833699860) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 8043618180232095678508) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 6124985639985762959368) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583272) (lf 8781532967083465801750) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416458905) (lf 1026930675263766600) (lf 12416458905) (lf 12416458905)) (node (lf 12819341489) (lf 8486403093894271664182) (lf 12819341489) (lf 12819341489)) (node (lf 6510321749) (lf 909828288926007304) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 855771897110446112) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 7305793463174249873470) (lf 1409359877)) (node (lf 1026915284114751620) (lf 7527172385566955733016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532526851584983048) (lf 9371972930014716657754) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 134155788124324) (lf 909828289194442764) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 647185) (lf 100064886702087) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 134702523875376) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 8191210134026410508308) (lf 1007735) (lf 1007735))) (node (node (lf 5704687637) (lf 100064886702132) (lf 5704687637) (lf 5704687637)) (node (lf 16711622839) (lf 9372062976718496792620) (lf 16711622839) (lf 16711622839)) (node (lf 1826967) (lf 8191029983444245594120) (lf 1826967) (lf 1826967)) (node (lf 2089087) (lf 6272613645666841002010) (lf 2089087) (lf 2089087))) (node (node (lf 2214813717) (lf 1026937272601968724) (lf 2214813717) (lf 2214813717)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 8191246156226359771144) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 855785095276511268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3293535) (lf 8781560015069509140550) (lf 11074183301)) (node (lf 1400875) (lf 8412724187497681911832) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782538) (lf 1103475376589717516) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1108012517094375590) (lf 5903633724897170210836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 954846689523597323) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 125358956118106) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 1103492972534120516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 139647037456436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 981894675969933364) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843353) (lf 7231844327605877866504) (lf 1843353) (lf 1843353)) (node (lf 3260675) (lf 6494019610548032061466) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 6375596059) (lf 6375596059)) (node (lf 55530236715013) (lf 9371900854828492554298) (lf 55530236715013) (lf 55530236715013)) (node (lf 140202699612367) (lf 7231790286609372577804) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 882806693175001126) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 13422362676) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 134702523662358) (lf 59928820162629) (lf 59928820162629)) (node (lf 15168258218) (lf 6125039689778361270292) (lf 15168258218) (lf 15168258218))) (node (node (lf 9731940489) (lf 12214919222) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 900814488306352172) (lf 12550824083) (lf 12550824083)) (node (lf 15101206673) (lf 5534653800828964536328) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 7674593214670058078230) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 1035927978913873974) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819325111) (lf 1008926169741606964) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 7674593206973476683784) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 6272631663363885400096) (lf 3293453) (lf 3293453))) (node (node (lf 6509830175) (lf 102264782405656) (lf 6509830175) (lf 6509830175)) (node (lf 125907840311429) (lf 9371900862525073948744) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321377) (lf 6272586616372495335436) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 855785095679164458) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 891806191687614506) (lf 286725)) (node (lf 10805780625) (lf 123155503644696) (lf 10805780625) (lf 10805780625)) (node (lf 8412670170696942895236) (lf 8486511190180933402696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101206689) (lf 7305604284502109274124) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532857727317475340) (lf 15301640244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 134700241584150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 13422362635) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 1035922479140732972) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107586627) (lf 6493884492663606050824) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 7674611229068567592982) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929289) (lf 954865384912748602) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292319) (lf 1026943867054456884) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 7453250292487068925960) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3457353) (lf 936856486981271620) (lf 1335431)) (node (lf 15235113123) (lf 954846689523826712) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 747674510937079820) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1103496268921569316) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 828755799856988180) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 17046683659) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8043699245025388494892) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916741) (lf 7305577260705321746440) (lf 14295916741) (lf 14295916741)) (node (lf 1040507) (lf 8781541974282720559126) (lf 1040507) (lf 1040507))) (node (node (lf 6107127827) (lf 954875280517398604) (lf 6107127827) (lf 6107127827)) (node (lf 12685090993) (lf 8486421108292781178934) (lf 12685090993) (lf 12685090993)) (node (lf 761933) (lf 7674701293364533772296) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 891800694129475616) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 8486403077401597247512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 1103469878763061256) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808136231) (lf 855760901994168332) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 10201653272) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1103503966308384816) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 882786897804951572) (lf 1007699) (lf 1007699))) (node (node (lf 116558434312338) (lf 112155286732811) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576050203) (lf 1026920777309929524) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716423) (lf 7231817306008113594376) (lf 16577716423) (lf 16577716423)) (node (lf 140204310388959) (lf 720660609754202138) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1279072873855795220) (lf 1144030862041055243) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15235326147) (lf 8265042167208377647162) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 999873891047030792) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 855774096133701668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3440993) (lf 1071965570348154950) (lf 73735)) (node (lf 102816082665643) (lf 109962706092076) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 1103496267310956556) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 8191029990041315360788) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 1008889888475185176) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 126458870415456) (lf 1450129) (lf 1450129)) (node (lf 14027448521) (lf 1103512763743715396) (lf 14027448521) (lf 14027448521)) (node (lf 1108019663920054450) (lf 828750302432985110) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 100615985488019) (lf 900819990360948790) (lf 100615985488019) (lf 100615985488019)) (node (lf 855786745484361882) (lf 981896874993221684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101239449) (lf 720650714149552136) (lf 15101239449) (lf 15101239449)) (node (lf 3547567) (lf 891813891624452122) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 1117018059967332363) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 9372062984415078187066) (lf 112713432342723) (lf 112713432342723)) (node (lf 1843297) (lf 666609717644263436) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 101166210678822) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 101166881767472) (lf 286731)) (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 8265096220299510841420) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023779) (lf 7231844329804901122060) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 102266795671606) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 1103472079396962336) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740299874350) (lf 720657311219318804) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14027202705) (lf 14228217940) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 7527091331768779194412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 7453115184498247565320) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 101165136936982) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 1026922976333217803) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309487) (lf 1144039658134208564) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 7231916385199915925512) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 765699904562872352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3293515) (lf 936857586492899398) (lf 1597579)) (node (lf 10773132750418740527108) (lf 1116976278525083672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 9371927890719907987540) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678058756990325784612) (lf 828759097855049740) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1103478676869480486) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 855785094202769428) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 819749699509993516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150539918246993887276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 666607518621007880) (lf 14295802005) (lf 14295802005)) (node (lf 1007709) (lf 8781559988681230073878) (lf 1007709) (lf 1007709))) (node (node (lf 120409073901723) (lf 1026932874555457612) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466222612656) (lf 8265096208204882935862) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101305045) (lf 7453367386077380771848) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 828753601907441700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 909834883848290372) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 9150503878454858579992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 134702523547656) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 83571943833624) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 134704134553680) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 891794097059708948) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 119852807651339) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 900822184887795764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1108007568218308758) (lf 693629116385280008) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140204243271870) (lf 828752501724708890) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 1026940568519524363) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 7822338323837052616762) (lf 15235375299) (lf 15235375299)) (node (lf 17114603743) (lf 5903624713299868942348) (lf 17114603743) (lf 17114603743)) (node (lf 3326251) (lf 891802893152731172) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 12550774955) (lf 123156845821996) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 134702523645972) (lf 14698504387) (lf 14698504387)) (node (lf 16040878283) (lf 6125012668180596998164) (lf 16040878283) (lf 16040878283))) (node (node (lf 5435957261) (lf 1116976279532273688) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (node (lf 114912724066449) (lf 108859503738950) (lf 114912724066449) (lf 114912724066449)) (node (lf 958517) (lf 8781370837496880168982) (lf 958517) (lf 958517))) (node (node (lf 6715326495144419672198) (lf 954863185889493046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1144026463994478644) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 7674584199774221926408) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 7674728324857902694426) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 9150503904843137646664) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348640) (lf 7305586270103599759372) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522869) (lf 882796793409601574) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 7674737344151785357360) (lf 548899)) (node (lf 11208532131) (lf 7379472332187444281368) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 9371900864724097204300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 828752500785184780) (lf 1892579) (lf 1892579))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1103496268653133856) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089199) (lf 7010501419716539875348) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 15301640203) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 9150404810258172526636) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 5534689829625983565832) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 7453367393773962166294) (lf 2023607) (lf 2023607))) (node (node (lf 10268876937) (lf 918844284206678088) (lf 10268876937) (lf 10268876937)) (node (lf 140200551833759) (lf 7527109351664846848054) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869909) (lf 855785093397463048) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 891813892027105312) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 111063023288394) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 8412535036313332006936) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 9371972926716181774420) (lf 44535120437257) (lf 44535120437257)) (node (lf 134155788370116) (lf 855785093665898508) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 134701315325990) (lf 6375989319) (lf 6375989319)) (node (lf 15973613744) (lf 999900282278887444) (lf 15973613744) (lf 15973613744))) (node (node (lf 5704458261) (lf 1116987274916986924) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 9150593961442522431532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 7231799291609604079624) (lf 1728663) (lf 1728663)) (node (lf 2007229) (lf 8781650060673777647638) (lf 2007229) (lf 2007229))) (node (node (lf 981886983952621706) (lf 1008922874092453972) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103366442483872) (lf 8265123229802647207990) (lf 103366442483872) (lf 103366442483872)) (node (lf 1826911) (lf 8781532959386884407304) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 828759099465662500) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3162463) (lf 7674755370644922777670) (lf 10000375941)) (node (lf 1035927981061849222) (lf 9150539907251877609496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 1103503963624030216) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805189808295) (lf 936825695286984716) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 819738704393715736) (lf 1695883) (lf 1695883)) (node (lf 1369121227842879504) (lf 136353669906516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750363153) (lf 1103503967247908926) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007251) (lf 936830093333495828) (lf 2007251) (lf 2007251))) (node (node (lf 10256524826167014998022) (lf 126452897726516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276715) (lf 1035930175722176564) (lf 105015911276715) (lf 105015911276715)) (node (lf 1745049) (lf 6493974564656153624584) (lf 1745049) (lf 1745049)) (node (lf 3195139) (lf 6272640667264605274138) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1144034161448697946) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 8043735281518988918842) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 6493920523659648335884) (lf 14967070927) (lf 14967070927)) (node (lf 3506477) (lf 828755801064947750) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 134700107366420) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973761226) (lf 7231817312605183361044) (lf 15973761226) (lf 15973761226))) (node (node (lf 3288604689) (lf 1105972) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 139654620758136) (lf 12282388643) (lf 12282388643)) (node (lf 15101206729) (lf 134703731245130) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 7674584207470803320854) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 1008906381418037302) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 1035944469373550644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357895706) (lf 7231871349203642138632) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 891797395594592282) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 94568200896536) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 8412670170690432434248) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212113) (lf 8781325796003048243212) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 828759099868315690) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 999903583229689918) (lf 1204357)) (node (lf 11476983971) (lf 9371720692151699734552) (lf 11476983971) (lf 11476983971)) (node (lf 13893165251) (lf 9371954907919625748556) (lf 13893165251) (lf 13893165251)) (node (lf 1859747) (lf 8781388846397831544844) (lf 1859747) (lf 1859747))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 139650191573046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936861435992506508) (lf 1103486373316771876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 7305658332095684329492) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 8264979109117012951084) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 6272559592575707807752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 7453376400973216923670) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416393353) (lf 1035937874518523976) (lf 12416393353) (lf 12416393353)) (node (lf 12819341473) (lf 7822338321638029361206) (lf 12819341473) (lf 12819341473)) (node (lf 6510321741) (lf 936849886690279432) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 7305793446681575456800) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 882809987549134910) (lf 2483101701)) (node (lf 125355869642884) (lf 7822320290746845429784) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 9150612004428334268512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 100064618266635) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 139651399532616) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1103486374122078256) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 855765300040679444) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 102258474123275) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297241) (lf 837769590141796404) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023623) (lf 675614717875765256) (lf 2023623) (lf 2023623)) (node (lf 69826438225983) (lf 828750302701420570) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214813709) (lf 1035944471588290644) (lf 2214813709) (lf 2214813709)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 891787499989942280) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 891813892295540772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 936857581124190278) (lf 13221666949)) (node (lf 32438613270563) (lf 9371972893730832941080) (lf 32438613270563) (lf 32438613270563)) (node (lf 12175256455500754599946) (lf 1103478675124649996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720617126) (lf 6124994653782087483412) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 954846693215076376) (lf 1433759) (lf 1433759)) (node (lf 1450159) (lf 126458467762266) (lf 1450159) (lf 1450159)) (node (lf 12396644407632502259728) (lf 1103496271069052996) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 6051225692985136201750) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 139646432870411) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221098) (lf 1026930672914726964) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2040009) (lf 7305631303900850290696) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 828755800259641370) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 8412697184591615311930) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612319) (lf 7305577262904345001996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 891813892429758502) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 13690830900) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 1103489670912180246) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857051963562) (lf 6272613642368306118676) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805715085) (lf 12214255627) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 918828887084269612) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265082710607389065360) (lf 5682227753418909384712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 8191102048734865047574) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 1116992772206690358) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325103) (lf 1026940568519524404) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 8191102041038283653128) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 7010501426313609642016) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 109961363914776) (lf 6509830169) (lf 6509830169)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025113761) (lf 6493947545257412608012) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 891813892698193962) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p36401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22343b5881f00fa0024207481b9036227441b84dea3cf01cc15f80e4a3cb134435d51e3886e13628f0c4f10d75477e84683b2a3bb076c04991dc8f870c2c3e151dd8232476e1859142a3b311cc26d51d7807602928ead1690f95474e07984b12375473e2548067077e473a8e8c067239f10c420851cd81e612dc32291baa38b471406351cb913a20dc26d51c982021aea8e3c4f501c947163c2916900fd1e2e3c580c6a3871cfc2e251c18e7e0dea0abc06702ee055a8dfc30904a5425e2f49096a37b45a441d51bb88661d6e033875a8ec31d8420a51b984f20b4a8dbc781018d1dbe3b7888d0fbe0b6211fc23f0491222e452888b0da146d602e91b38332050a8d8c067007e01ea8d7c2e3076546b61a38376a35705dc07882ab0f8546a60338041087201f28d3c5e909bd447639f86908f87019c8aa885f0f86091c00980072239455603387730f2a45528a3d14704994696033817702b5202644088088f3f452c3cf51278032031c89387568f9b217c3e64817911a205a8d1c2190541209640788248eef1ddc06351a180b20a448cfc219046946763c180c6a12f031c26f90970f01466e16186b2a3330b8c1505137842e44da8cbc1a914b546568b4877aa32704640aa4261868e0982884c0732211464604a8260a30b1ba48c247fb914a1fea8c7d14b0f651dfe420880f0efd463602e8142a243026408082972241462e15f82528e3b1c748c4c73311222294451517b813645ea8a8c0cd01b2454238fc6e90a06165c38f5109857e44228c3d0cd0bdd461637c871c909f229442751838d0e1ad2449c89511251e263c480c6908b229442251818dde0bb4181517f85da0c028bec1ef073145ee08f81b8a2f30bcc1b8834aa21b03fc88648af916222bc87b5177898603928bac4cf0bc91eee07e87baa2e701c40f9831b02dd45c606391270f911f1e44e87c6a2df1f6c16c4755812e12d406387810eaa1f6c8b6c2af05b145ae44687bea2d322343b7515f80d6457a8b3c06902ad450e03491428ff322c43fc516581c20e628b1c6ef060243d438e51618f92454c16a515f807a01ea3bcc89f0ef142163688733210a22223b4c6e90ed243da8acc89f0f91451e8a387bea28301ac8ac47778f0222743bb513d85020b523ddc09922791d8641280c70ec21e2a3afc7bb0f861d543af876b104645028aec785018d1d6e06387810f0a1d543ad876b103e45068a0807ea2b7223440f5159842a09228abc3bf082d455603d800502a9454e44f87dca2a30144042514f813e453625e80e4a29345240635145a28a031a8a5c88d0f2145263c89147911a1e128a2c787216605528a1c0c70f0a1d6c3c8815c8fc71d7c3f1514180121042886c099221944fe44e878ca27b013c057512580d2449289dc171010944e6034803f01e205dc887c07b018e443c3b55137859601cc18c82528f4322043d05119a2321eea89ac1d902a944ce1658334a26322743dd512f80de02123cec89f0f3944b644e881aa257031c3c2875b103e103a894c0c70f3a449e44f8782a24b0464891c0c70f0a1d6c3c88156a2430164057511f823a05ba3c9c79311021f0288ec15500f6446e3c69119913a1daa88bc75f0f8508fe3e180c70ebe1e2211bc237004208fa0dbc09b036d445610a8246a2270b4c888c0c70fb6443e44e8780a21b015c057510b819a033c1cc5109842e094a045c06f0115441e2978148a20b1be43a19103a0e61c6a880c02321ff00d411a508f80aa423a87ec7430ed322bc3b488a191421cca0ddc09b037541d637c90748fef1a743a747678ece1fda3b2c22104461b9a38fc52110921c7c3b28898a1c7168487150fb82ca0cd287cc1a9038d43de37c90eaa1eb22443f3c8a50fcd43ce17b8036a1e342ac01b50ef8432016411c47458e021d123f8c8b10fe143b642288a510c943ae3938744a1d322bc45887e4a15b0c0c3f4c733215a1fa2873c6e90e3d43962d6873aa1c707fc2f750e189ea1ada86fc7ab108f2254423484d909a22c43d350dd8e0a1d3a3cdc7650f35436e02e82388feb22c442647638ec61fd418750d98f56435e44a87e8a1ab0b9c16f80e4a1a70b1c13a50d18b5a11ac24e50cf8bda4336449889510cd18de3798636a197007c0198402a193086c10c8364a18f08641478274a18b0e0c1b050c38a92151409750c180de041c04250958792425285fc17f023a050a85ec36b06c9201644e8804a1770db439d50b981a2038410650b780ea1c4c21250b5904242ce4408792a1631bac31990af8e6621c4856c895114d42ae10d821d0dcd42a60ce856aa14f1acc35d82c3214b133c07250a38b621282850c4a909b9061e08281e7030e083284fc10500de066c2278086a13b064c2b54857913a215a84dc06f020e022284cc4d91036425e44e8836a12b027c2628470a127181439d45f78bee1cea2fcc1eb041a17e439d5087813e0f0c8435091897e01d421f83c10849423e0378109089a0222846c1eb0bfe13042f2508b80de12fc2238424a11301bc084844d010d421e24484bd08e1421645888a0a107087c13a50818dd21c74316889110df2294437507f850a41f639987d5110e22a283dc5b10e7541e632a906aa0ef16542ba50758e3a1d0c839c88f20e322c4457506f825a06d2836c6e90dfa1c7a287c50d0a1e00da835c21f058a096a38dc6e90e35) (ReplayFast.packedGroup 6 0x4a6e9048402a5330eac39d5297897e10928e6d1cd04c94a5610891b12232091a949c449010d4a462568828a51f0e9c39d528d8e1e173c3a8528b83ea05ba944c6ad0e9949860839260a50f184431b52858d2e19ea930c05124c1480e0389202a507038c27f438187020392940c2c103ee1e42852c1f7214949fe1dd840ea4fb1a64072527b80c2100a913c1f300e2489a93cd209080d49de1248017082149d619683250dcd49ce15586430d19429616790a4a4e3184433e502d8a8240b2937c2ed069149b6227808a9cab39343228e54803342cc00c526b897e13fa918d2310ed549a611e80350809499e414878b0ed6209403f8009081d463e8c79166a4cb1f144128412a4c70bf40a15261832a44ba92fc85f0d1d49760138234a4b71f8c16c52598b661cea92bd0ab047949568b4807ea4a713341e08424a4a3014c89751cda39a1f2a927c645249b0eec208524b84ee02ba924c70f0e99491e08e816ea48b076408c9166a48713dc35d5241859e48fe26680e4a47b13b435d523b846a087433e5239a166459a91bd0af0c6148d6018823ca46744fc89a5231a27e055a917c103092e02ca916c3c1080d483e3b987e305a5458604a827904264582904c3c7078a1b9a8fdc1dd105147de03d911b2269478e38785cf0e994776028912ea3af229c43485eca3a7043427f51d18f8242cc0ae51cda2d647d28e1c177226946fe08180aea36f1c5c19c51ab8e2e0cc219bd14b02b90cbe19786df066d469e08c815c8f0b01cc3c2511d897644728b0c2a922c106060488180847f01ac11f514780d6451a8bcc0fb23f5455e04b91d2a2730aac8e6475f80da1d7a882c1d3227141de035920e84c30254130507581ea478a458c4ad234d22b604b91f6915712ec8e148a9856e4772452c4b322ad1da6393876891471c9c83a489f83a6482244ec075237d055e0e98156912b074c8d5488d89564742443c09123ad2216395917891071c9c88247458e4e1d1203fc06700fd01ee033807a8103019c040407d80ce01f2041c067010515de39485768ae71ca42b9462f8dd618ba318c6eb0c61091e0358246814b02440524263812a098a0d5c0930355104e0368412882301b4208445b812e116a207c06d081d105e0368416882b01b420a424b80d6092a127c06b049d09260358248849b01ac126415d80d205720acc06902b1056e034815a82ab01a40aa4459812e116222ec09708b90c16377830486071bbc18143078dde0c1a292c6ed0a49148e37685228a431bb429043018dde0c02132c09504c9117e04b845e8e831c9c3a043498e560d222bcc7290af115d6394857491031ca483b434f8e560d3a1a6c72b06990d2e395834a8e431ba4390451f8dda147a3a1c7270e8518ce37586328c571bac315462d8dd618b2042c071010921c644a887090d7229445147d1914a1f423d4c8a50f511d664468758905322748db4811913a20a2401c81110051fbe40887ee8fb320443ec47af90221eba434c86b10d1214e4358852909321ac424483590d620d23d6c86b0f5921e644388789067221c4194827910e209a439c88710e51b4645886d0901f203c442487d901e21f2430c80f10c1210640788409033203c40c485f90be220a43dc85f10f5216e440885a8f6b22043da4757913e1d5a40ac89f10291ee644f87b88e6722b439948a791561cca451c8a30e65222645487328ebb229c39946d191121b4200cc75d00311d663ac80188eaf1d5c00c522b868e076c1598376a3eb01ac8fa5135823201a489a522981fa013c897518b80e6462a8bfc6ef22fd434e04e90d2a18f02748634471813e11c205bc099016d02ce04c80b28c731bcc31c507980e641e2129c07304a5096e039825a84af01cc12b425580e6095212cc07304b109d604e8274a1070274841442580ea10920b7c07102dd021e0378086811b01bc04640b1813202c2057c099015d02d604c80b48c7b1bcc31e463b8de618ea298c6f50a61022603780888e4b1bc4392506f813641ba0dac09b036906ce04d81b28373026c0dc509b80a6426a84fc055213d41ae039906aa44f0b3c8bb511f80e2079c0c4816e82ff079c038817f223d489630e80368fab221c3ea5223855a0b628afc0f322bd48861b6829ca43f1cec36a867ca43b0ab48a9c0f705a51f268a987c8a277013c07e806f2275464e0ed806b0616464a90dc83709b948660f585fd0419485e296814ca2c3458413152158bca484e288858ea35b1a5c3a95115a2aa202e42f880a8f7f0adc03581db235a1efc88a52118e720eba907c2b703b60d1c88a837b0f7f1efc44688069063203c418520d80a64302042c0510109482e26184a0a41304540b98154a40f00cc2045205813607c43c8520383ce03923c3c2170475031e06387871102216c2e05171a2e20992844c055211148060378053011147fe26086b6a3fb1e1c06351bf821e12fc0724791821e1dde26080e483031ddc0524085830202123c2c067018e019c3c2888d0f2246fc0aa51fb8862136a8fcc0952285472e896876a8f03031c8e58780a20f017c8834783818e20ac3c151f7877e117a8a3d147018d47d61589114a3e7043c8f751f1903a20ae44f882aa3df027415e80e4a3db019c0638781113a1dac03f8007047d47ae17280e4a3d3042c106478d8f1a22743d88200903f031c3c08785113a)) (q (ReplayFast.packedGroup 6 0xc0c3f688491d124f241cc88f31e970dc47064e89813e02640ff85251b9e3a2423c890a9e93148479ec30310971fbc4254f3b9bfa0a047ae4edf8132027404d8df91e9609ec7a64edd8a16163a73ac01d005a08d24f7d19927a1262e04c809d054524a67a4830b1dbd1d8e79d830b1cb63b740e18dea82ff0354069898b12523cf40bf839900564f24387816f0ac626044ea82f30b3606a41a5880110a61d8c36087030aea27bc2db869d0e991d8e4c58f3d1252034c015816f0ac6260417980d502fe0e649e4876313a9060e01d807a82ff00ac069816f0306026404d8e751eca05fc7ca41838312060c7064f3b8132026c79d8e6f038637ea79ec36f1252262c01580d302de14f42b185430ea23cf29e8c36d0132007404e802d21764b1c1514f3d93020dc44fa4e83911221cc315492993163a0c7a0890106e224a2738c099013a026c6fe8f3d038639c29e7c9d706e225ca969c4b125a54f3630786e6a7970074016823aa3331ce404c809d233126be93889aea793027c04d85110bb21642757c72b10d53a0e06a80d31d063abc9dac3991e83027c04e92849d5f00ac069816f1d5e1ce40c1817f07613abe0158e0d223e39d604c809b1d5d383604c809b1c1a39d23b1c14f0ec53a0e4c5802b01a605bc0c281911d06062c9e44e838a8614f44c9898b029e25cc179876706de0dc43a889d68ecf1bf43b34e0da76a3a0c0e08e0c9ceb39d47a053b78fde4eda9e4c1a90132026c79f8e01038639ca3b3c30f21ce1d9c44d476383520d2c3b187fca78f00ac00e814a931b027c04e868313194f1617690ac8ed316dc1b88768a78716ec2ba4993813e026c909498da4e225ea4c5c9630056034c0b7809f0136158c4c986fd0a6e14f42ae85570b2226344c3898b0b42140c8738891108a14844a0c13d12814f061b682e3076d4c3e987875ca77f4d0c28f53bd8e720eda9ddc6970d6d4ee6374871b112221bc43586c50c594ede44d871a9ceb39d40e18e02a76b06f40df8dda9d5f3d9471b81c11d5d3e5671b81bf1f294ece162821f04a94ec68d493afa23605529d6c2bf27454eae5698ac107b22aca9d4c6ef0fce21ac1418306a74f089411386e6a74b02541548788a747085c12a53a189620efc20b91f108bd4e7e25a83bf0c8e105a9cec64708294e6e04b84b310514e6615b81e322b94e5e07680f71a014e560f7939386b606ca9c8c6ff0e854e3e085938d83d203929c5c10b271307ac0724eb19d6a10dc7585387857a0a2c9c2c21904e949460829250a707014c04348af915e223a4d6d383132e0f6c4d6538387be0f5c4ce538188ee11d46ee537fa31241b295ed2bd081d4df608680ff1bc54dee2558431259f4b3c20a53798ae211629bbc05d02914dd632a825aa6e746f426d537190d2229a9b7c09d058e03929b6c11502323732891c069224547568ea9190a6d709ec9b4c21523214d9e03080368f930b841b680ab05410b4e15482d30f9246429b2c2a9042609e4131536389721904208536181c6034412a802101114d36262934c9ccf399c29c8e62a293074c8a4815aa6bf0d6c86948678b3a17b44328867108a224c292852108561b0438d535d8aa21564201535b820202ca9acc37d05ea0d7a9abc37120da41cc8755355a0e21d029a9c60d0c594d4643488b6a69f1c2c392414d823e06ca0a3c14d003e051a9a6c3c90849102e3d781ca88031004011840aa697040c059534980b612449a3c3c308054d1617587ef06014d0e42488a6a68316ec2ca85eea67f2114437862b267b1b2c28f533b8a1614c299cc6f30e754cde3438740a66b0fe4298533382ca4cc638b854ea65f1c5c19943c58dc218e431b8061078a100a996c3f1250d4cae1b481b2a65311ac95753278ffa435c8c053258dea1cea991c71702ca0cca990c26f21794c7e3088676a63b0dbc1b0531b8b5a11ac2c453198c2618da98bc61107eb0fd431b53158b7615da989c093012e4b84281931190a24c3e4238520a61b1be4873530b9126148436090e6a6130f4c31553078c2a184c01b53058a161622981c5110b1547ae16e91eaa6030dac39d52e18b2e4b8297fc6a501c94bf609e81caa5f71c3c97452f984de19e297bc7330d7a439a97ac6110c714bce45082ed0ff20d3a978c70f070617643a852ef84de0d7a976c38325d14bae17186b6a5d31a5c3a752e785da0d3a972d18921cd4b8e26084fd01c94b862818578a2fb0b1c1ad917ca5bf01ac411915b222e45740078248a5bb025c25a8828a5b7026407f80e4a5b3007c11a52d78b5a163a96ac05b01610dee1a3837aa5a70efc21992d188224b3e8e5807ea59b07ac0868776a59701a445290b502b94b261568376a58f1bcc11d52c5808203cc21c807ea587185c33b52c1855a1e2495fc80b06ed06060768479008e060295ed1cb00f94aee2d485b1036a007c05852b9809e02c295bc0250369175e2eb85110b114ad60f6812503654ace387874ea563077c1858154a55f14442d485c70b114ab60f281b2a55703bc023847f01494aa60d981b7025a16228e6c2b1042a0d1c18591cca44b114404650698c3e489282bd069095a12dc82b5069a0d212ac82c52a78c96194437352a58216015c058814d0b661bd494c52a3861648aa950c825081d45c604a82b3068e45c294fc5b109394a7688c8248a3270c2c8c98793048d) (q (ReplayFast.packedGroup 6 0xc124b9c1650e2e15844b3496f8d821b0c7a449698e220e243a849678a2216249a6854e92a707a49b7492f87b64cfa28ec6cb0a3a18c2481c46b09452406307863691f718e431b8061268d239634280a3090f2224419848691bf16542dd857291af0fa41fb803691a3007c90348bd80b602da3f4c6ef0fd122866b98fdd085a3f7a3fbc60f083a19723b1c9ef00311c1e383872489d7435c180408fa53a01fa00cc019120500b63848724803300b42ad802d011e00644688937127a027c04c809d013626cc05192710ec613ac4ea476393d226cc06a80d3013200bc00e88e50b5238544e28409073227d41ef83711c8513ae0d48e0088af1c343fb427f81460a1a12fc2811c5100b600c89250aaa00b4047817f01aa034c064802b003a158c1068145276a1d8a099c1331be611d46f6413388ee11e478c402d81aa00b4129408f80322604047813312e6234406a80d30192264c9e485630e720e6410683b082774dc42f7413392ee034c064802b003a026c0d485550ac625bc46b820d028a07fc09b8e6c811f234404781a909d624ba047c09f11bd0066468817f013e23d4480827f12ee23ec46f896f0b4a263445e86e90e560264047809d013606a439988a10f5e1fd4970893d12d2028c22b8dfd1bd6072c0e4825f027604cc00c889e927b16c472d48fb91ca25cc0d484eb813e026400e809d01363d7c700827d24763d3a13fc17f11a223d448086fd09d6239413f89cd0b5e23ec3428e5b127923ee47285af1006396c4d748038dd21cac972427f8dd2035404c809d005a026c2cd81a905e61cac7af8e011dc609fc399880306960c2c1298f588ed308241db44eb91ea2404374872b013e027427589b70b4a49c44ed86830e661fbc4b3895289d723d446888fb013e026404e809b135249c427589bd134e1a0c05185a71c0206a44da8e150b1a1da44e449a991ea234447d85a509d60bcc37e86e90e56027c04c809d013619ec33e86870dc2182c2c789a90d0a028c7008697114206a49e789d720e21d0a275c09f013a49c404c802f003a13aa47dc8f5120226ac2d885a90b260bcc37e872b0dd2234404f8099003a027401692710cfa182c11c89a9014623ec70b49a9927a269c8428503135126ae2c982f30dfa1ba4395809f013a26dc4d585ad139a140c938867d13b6182c3419084935723444d580a3136e027c04c802f003a027493889db08120f7c71c497b9092147a4b3c22d22fd2406468890112ce25bc47289730352155c2f380d30192026c70688d692cf234448085a112ce1ba447a872b0d064dfa4b3c09f013a49c42f380d701a6026c4de88e51e8227442f289eb035216ec7b449018b4223d4374872b013e027471889670dfa439c448888f10d641c43418f410cf627ac48086870e85259e2d086e9131a25ec435894d112204dc39088d70cd215844b34e478d2a1ad2718c09f013a49c270cc5a91c29383610681ff1e7d38268c7820091a323444f788f489d7128c25084eb080d380e1818dff8fde226c87349af8b4e166c4d449638132007404e802d04760a8a3b1ce091c1a0d1c3b1491190e61faa487c2eb026a0c0a485c2eb06052346481817f0132027404d890f11a2258c70493c711ca16cc488890b0352028c6fe4963874639fc0d48911033a034c06485ab0b524f1c1068e0892531ba41b888a2920325ec1b889ea91a305fc4688925005a09dc04f8099003a02744b183a124e219ec11c869512020d1c494891f9232198c48f49299c8e09f47e3490184ee00b400e823901aa094c04c809b120226bc13e89291ea126be6f58dfb0616380a205c40b0e651d8e04c809b0ec638324b1c90f0e7203540698963276a0eca4b1c2770132007401683a312c60d1c71882351c31258e13b801d005a26ba487c17f003a00b44b183ad0746243c73f8dff1dbe4b1c7384e7f81aa00b4129809d01363b847ab8f6106162402718c27d04f238c2738c3a90e75243e1d483a3075a0354016825304ee027c04c801d013a08d4480890f068e49c447d8e188fd31fa48bf490f84ee00740168235013a243c99c88fa9cdf22443f3917e935f37fc11a8ede92c7258c04c809d01360e9c4d78e6f1e7637fe04c809b04fa09e46ff4e6f873606a47378e711c1126be1cd83a704ee007401682351dbe06a44d78e6f1ce30d1c7064e199c3209ec7dc4e6fa78e239448848fb91f608b448c4e5b813e026427884a09c2b027c04d85cb0b19382604e8e711c1206fc0e08e7e9c1339c404c809d1baa06f470449af8132027470a81bf1ef9258e04f809d243d25362ce86e9114e1d74424930a927b027c04e8683135d243e7d98ef106163eb2468c55511a1239604f809b0b563b72468c02b068200740a188d111ca258c46b893d12de0bb418185a50fda1eb4424890f0a42169404f809b0a02140c4b992af25ae3a244bb490f8b4a034c064809f03f608340e381a911bf4abc4b948d1921e234409e88de921f04dc09a894c91cb243c2d288e5120523ce281852091cb00ac1a0801d028603540168253019244bc0bf80d30132026c47988e50ab608344f18911035234640bb8e6c93c7396c6e581bf1cb92396179809b11a2239418181a90fca396c73787f906160d2a479c341132600ac00e814301a603242d485ad041a23cc9e480d501a60e647a589e291e70bcc06a80d311f6) (ReplayFast.packedGroup 6 0x4f462169026a79f155c6b253c9852a08d26b2c0250036052a2f5c07500de35942f58d9b087640c2925d24b05a947367ff827b20153d168e68f45038238428e6c1c3037a381a733d13f02a917ae8e684371aca109c06d807500e217ac0b88e671a7a4d1c78a81771f3d399e2f58171239a359406c80cb00e2399c10693c69ccf05e40bb8e66a78f01d40388ee902ea3a1a2f5d1cd1aca135426b85eb118e10ec03a807300e2006c0138ff31e4a3b3c0ce81151f4e055c3c790b30ef21dc48d8915f1f9e406411a8277052e221c72853358a1216cc99a53b58e263d4281ec6f90e81198638986170cc13fb623586768bd7473421b843b1aca134c26a84d701b6066447788d90e42224444c884510d217ac2d085ee8bd722e4098807500e601c403285eb0a4a236c37a85b30a5e3c547f6930b207a4dfe1cd873aa6170c2c15b9148a39b359403780751b7a4c2c26984d7239a05c40cc819d1a4e357c037807500e234e40e9811500e635e489182b7055636941d08d90a6b306f46a4530b80de01d404b80931b7235242c2929ca39b01d46b2806f01b2032c8e6820d1abd473621380db00ea3594037856b00e234e426a8dbf086a36b49a38d2702e623bc46c866907f223aa6b2c431085e134c26a84d709a2109c06d80dd01b201cc0378d651b423eb46c091cd0ad605c498585e50d664a743a58d4f115236aa8e6c0db1aca01bc21784310aae10a46da84271f5a4d1c697811500e6360426880dd01b21acc69e8f4f03a605cc8e6930b056e17943a58daaa61710bc218806f01b6109c2148db5268e34bc7d68d6501b2032c9858f4f26ab06741065347833214bc2b5530b83a615b408a81bd22ce353c3c7858510564adc6e1465f8e1a197a968d1f108b134c60de8d30a593009400d8142a56f0efc22c512583b2449294ec0d9256d49b60e18d52a4ab224491dc7e70601487e1859144a40f474468d8cfb037e34628e8d1d11a0207046a151d1838606f467f51cda246155c45c51279dce366a7e3c07500de366c2178da09f7301d40378d2f085e349a7d9c017000e4b427d6c07500e201bc69f842f1a713d3e03a806f1ace10bc6af40db805a0d0406d88c6933304f44cc4eff80ea3bfc21884371d813bfe03a806f1a4e10a469249b580e201bc4da415182a605448934ee7886210dc8114e618ed644b420740db8abe036a6e3c70b067a1c9206dc17101b601bc012801b120a00b46e38431085e23dc2aa81491f6624326e3cdc700de01d40b88025003623dc2aa8149121a04e46934dc782e201d4039807108763fcc7d68f249acb01d40378d6520c610ec6de4d65886210bc6e34d1f92220c0268bc36f0671036e038806f240e05c42aa8d3d01b63a844dac97d136a3484038806f13c705cc69a49b580e225f40378d5892fb25f40bb81791cc125f674081751dcd036e90381711e9e157c4be8d651a7a155403a807101b626d40bc81751dd23bfc77649b59e9e481c2af80d912fa15546b280cb02e234f475080db00e2009400d836d06d206cc05789b502ee278a4dac0751d0e3bfc74740db82e23a844da807100de345c0398d1d01b60364012802706da0da41cd82750366348c68f91cd1a313cd68e8824e9d7b34ec0b98d2a9d43009400d81489acb037406c85e50aaa14ec3788d651b53037406590e509fd35fe0ba8f0c9acb05c47dc8fc7120925f62aa897c9a7b0364065820c92fb1c24392855f240e1c2403a80710a9e1b84039865d12fa05c4012801b029234f479a817502ee3a3269ec07100de34f47508d6492fb35fc0b8807500de009400d83a3067a052475e8dbd1b8e36a44be4ebd80ea3cd40ba8ebd1db23b34185897d8c8a25f279ac07500e23cd47918eff88662412750c1731a5936a6038806f1a7a0c2c6d44d7f82e201cc038806f004a006c6bf8eff02ea052475052078ac6231a8e0d35510c5469e43485a10bd9397e03a807300e205dc0bc8e5f1cc61914734519982ee05e4732465f80ea01cc34e865e9e9f158c382855f120a3d3c7dc85551f8d42162198f309f8f23dc4638075004a006c486814902723b2c2198ed69f73241403a807300de00a400d8dbb1b8a35f421586451b62155448d8f51080d3ece09c8d2e9f5b0cf447e88c7004a006c0bb8175061615540a48e8f07463afa7a7cf4f1f2b1a5c35a4f7d841a0eca7b4c4950e7526de4da89b69ecb212c8c04f6185ea0ce27afc7050e493d7611f8f57802e105a7a8c07500e6183c32e4f4f8d62437438283a10e493d362c084709e971dc44108431081e002403e4f3f8ce619d432c4f3b83aa4b22778d11b02b53b8e155823e8ebf1d7c12442298dc21b941144ee186d60d8276fc2111dbb0ae41244e8989b2495441d4e7f809e03f40434e6d80aa49b272dc4cd0849390e35486170cb138a62488e15878611c2706c7110e9d380615780ed22b937b63b28252905f116c346885f105d37ae2b881aa94a7078c15d91c0945707648d349f580d207843c449eb81fe02ba4f4c5852129276e158824e93af077c0ae49d58b5a118c2eb49d181fa02224e6c80f0d1927261ff805d0c7527161b49358937b26f409a813d14a526f6515813716e926de46d813d119d26d609b8135129126ce448886f0c5526be1b4873a93571a74386874c93531bec38d49a78a12263638b86e69303014404549778d9a)))) (q (q (ReplayFast.packedGroup 6 0x1e5a0a2c42701ba032c014801b067e0514201852f118a10c421988a51dad231603784270052006c201852f01ba032c7dc8d2b114b4d7427f41459aca009400d8145067e231445289dd086613c476b49dd80de13c469548a5918a103419f88a50866229423984b700e601c40328ed71d4639a4244849703c23b546f38097077e00ec07488fd082e4e7c76d86b11d5a0aac9f58e5f02e234f474748fd903a2366415845a914b01bc23984b701b201cc03280251a5634742448d29077e34bc32288a5103a20ac22c856d0ae206d468c48c5867e01bc218842f1a5d0cfe03a833f11b22312478c78b10821372470c8610b81236673c8d64919b01d403886e10db6153a19fcd65084e0cfc73c860100ea01bc4dc873b0c0e036406580710052009400d8d271cc63a1c0bb84f10162100c6ef856713ba23640d980a306d6233219fc42700ea359420685b701ba032c03884ff092a122473c8e631d920784259833f0a4e16242ab807500e2398c0378d270b6e34f4743854f02ee1c3c47088e70b7623c219fc06f00ea037406584ff1cf2349c24b8ddf01d200ec0488071092a00a400d84071d561c8c7a8833f1a7a259c94e89dc867f01bc03a8d2700e63a7c0388e63033a0cfc743891b11fa091472f4eab80de01d4693809100e2398c0398e9f00ca15ac0b893eb1d561ac49ef8ed09acb01d47598d6527e53a863f783069acb35942138eb3081a3a8403780290036100c2448d9d08e636841df806f00e635cc25b80d900ca009432288a5103a20ac22c856d0ae206d46a24ea1881a12dc6b284270052006c7598403092e1224039807100ca10cc9ea90371e1e3f9c720809703c203a4750900f27d605c476c4ea180e63f9c0388f0f0052006c2018489206e0194358903b1d420ae49cf8171268d3ace03780750a5e4f5c6904d6580ea01bc6b2852f1a423acc2188eb49acb01bc9fa8d651b3e10cc81c4d65a7ea01bc2188d651a414fd603a93f39aca3aca9f8c6e50dbe153a9f7c71b27db43d418153eb81e60aac9f3c82922461dac002807aa7c733ac21b8cdaa7c3085411f4911922218ca8a0c2b122814f760ef87c2a7b722bc8c253cf8b62100a8d3c36b03653d86065801b016126e6014801b0dea1bcc20349ad9b8211e468849a5935a26941ec89b891e7165c479486783323d82206c40d1d9a219a7b0c5511d4137fe6ff91809db314bc7504e798a5e39e2766c5511ac939e60cc8ea0828b14bc0cc81449a5b36842158d98881b10344894cef8e2e3d824efc8910fce242a462cecb00ea01bc4ef8d2690cf219c03a806f1a4e231476589df88763b3a4eec07513b339e474381bf1bbd2316206886700ea3b3476785fb01b6277c33389d890cf103421380dd019601cc0388867086210b42198ed71d8e3ae47518e691db217ec46284ff08e6122424b8ed51bce12c4968803b01d227743238edb0d623ab415593da90cf219c2ad80da90cf01bc0398d1d1a5a1034433855d13be34bc32289d98cd227749da89d890cf01bc67785fb10cd33be03791a710cf3ee4695440d80de179c2f5840d01b633bc6958d2d234e01bc0398d1d1a5a01d469385e701b6109c014801b0aae14ec697842b0c8a34942038f5110cd4d1e410915b216645740069166a34f109c06e80cb09fe11cc037856b0b664cd42848531091234a403780731a3a01d46938d2f25a219144f289ec99df179c206807500de33bc4518d9aa0c71a1c03a80730c824f726e4c42b1b6136de6e4842b1b6d33be964840d00de06646d0842700de10342f580731ae6036c014801b085619146cc852f080e4ed4433c9ed10ce26fa671c60f0c712796333866913c9228e0cc92c88c5718343154689856e1f0a206d3e1279e17ac206868900e601d43308687084e036c0389347033233bc21693e71fde414467186b10cbe34f480988a31f4133be06d807300ea1984343807120be33bc7f98f250d62197c69e90191f4e228e07982ab02ee074c3e188ef114623c2344c075084e036c03884390866469c9a3819920923c5429d81771ea24f8a206d3e1279e17ac213840d0d1210e483191a781b601d49a381991a7a3e7a831c439084e036c03a8071268e066478a817711de199c476503f935e06ca344c07500e23c940398ff320c6036c03281991a7a3e9c078817711da23bc45c89a90df6223c44c907110d217b42ca88e10bb223c487b87410d124c2a206d3e1279e17ac21380db00e601c4032842d08664f9c9f58fef19c6414c0cc8d3d1f4203c40bb91a711de22e4323840d2616415481f88a30e9623c29f5d3e1279e109c06d9346a34f469c4f653e7a68e3c6a9f0d3cf0bd6109c06e80cb00e64f8421684331dae3a8c76c8ec709fe122424b84731daa379c04b84b1077e00ec07492d127ce3b6c9f4c2b90c8e20ba9f3c0711cd201cc75186b11d5a0aac48d93db9cbe4f6c7474e5f80ca397c0e9910ea7cb1f9c18352d1877e12c406e80d90c7e197c2f2856d25a2105a9f0c42701b601d403880290036398c76784391d824f8448d93b5080e155c69e8e8702ee4f8e477866911d54f863338920a7bf01d476780731d3e1a1c32193dd8cc2246a9edc19d1a794f660e98dcaa79f01d49e793d79d664f562198eb8a79f109c06d8075279e15ac29793d2a34f1c848d38898a7a74f4c21c842d20614f4e81184332051) (ReplayFast.packedGroup 6 0x219c7e38d9e90cf0a6c03788671d8e34b2433c14500de01c47638d35022a01cc6b98c4f053622942398489092a367425883bf11b21e3c9588edb1b2e07646a288670e753b6e763806f028a01c476a8d34914b109c06e80cb0052006c4524ec78536109c06e80cb00ea10c42198ec701d203c49e990391c823e6424b860709fd3646014801b09363642763cec7028a00f403d4ec7853610cc218842701ba032c03a876b10224f4c81c8ec70c0e13fc2398489206e12c41df845a9db3074c76ac11522cd3b1e0378145026201c40d088c6914707848b3429b80ea228c76393d31146051403a8ec7199a0a6c21380dd01b2032c0129031087640bc30384ff092a125c71d81c1207e3d9a766c0cb0036125c0584ec7828a228c14d8dbd075a3b1c0ba83a31d8e01d40398ecd1fe6417c80c9045055603d49ee4ecd80ea01cc21d8ff1202e410c15580f327b93b1e03a80711e4210ec7924dbd81b2032c0ce8db78c0e0832677ccef086e10e482f4cefa08e10ec82549dd8872336a14dc8a3028a01d414d8f9719de3e446db8f6100ea27747d34db780ea01c4774811500e63e2409893c701b200947a281b3068a0e847cd81df056e0c2c95892bf0f2933be0a2807500e20a6c774811500e63e2409888a3278e0364012915f05561dac3e3913f25623e6c6778e111e8a4e540d98f8d068a4daa677c14511460a6c03a8131278e01cc7c4915f0ee61f8c15580f30196006c92549dd887610e47d284971f3d1f0e08a8dbc8bd7179c2f5429b8536228c0a2817901e20364065807500e601c4012801b038606f44ee8ff11e42393c7ba81d3015e06cc13b83450f8644841468fcb200a46c410882b123a91f0e01280d903660d1403880751e4201cc7f890171b6e457c3e1876b20861f1c9ca936920092776451807500e210ec79288a3087601d40398ff3028a228c21d8cef038601d44ee8e509b7b48c48af4d918a56100a6c2c5ad0941277606c8025036a277414d88a3028a032c00d80b1015e3644890828d087610dc03a8ec71d9a12446de8fcf200e025c6c24ecd887610dc03a904a9d8f01d425684a91b7a12442c290489b7b01d482d4d9183a6009406c81b3087605e407880751b6e3b1c6de8d910952416a763c0cb003602c406c8025036a16b403a849127c61cea6dec095012e400c1ad87c3208136de03a802505560adc1589011272a3fe26c8c1d302f203c401e8065221d34de3b5807a99df06f403a8f7693bb0a6c451814500ea1ce44ee86090f6606f469b843b19de3dda6c2c2b1220934de03a8e4f06a23dd2677c5c72539277614d8cef028a277403a81bd1ee933be03a83510f66393c4eec5eb12251ece0e1814486a3036406580250036469c057429b81b201d403880250536074c0e881d51dca3c4c1a8829b03a6228c0a289dd00e201d421380dd019613fc79284391e2a125c0e18dee8537228c0a2842701ba03640658075004a1ecc27f829b19de34dc39d85ad036a3d1269bc07503863192677c0dd0196109c27f8075092e126439d8cdb087233c214dc29b114605140bc80f1007a01d4038807b0ed644fc0e18def022a055a14dc0dd0196109c3d984ff1146051424b848d05351ece3d98cee9a57180439d47b3914605140bc80f1007a1ecc8b4807a9a4f006c92e4cef8bce228c0a28179191b03c410049dd81b2009403a8145114627747a281b50b52070c03a8c650e7527760de80d90196009400d80b10b62125c246829b13ba4abc0da49dd80ea323439d429b8196006c05781bd02f203c401e80d900ea01cc0388065004a0a4c14d836b03663dcc7a98f631eda3d6c77283bd2362045445f876c914701bc03a81451b36228c6af81c313ba34322f5c5e90bd52776037807500e234e40e9811502e6459c3ca87e30196006c057827719de27746c24cef80de01d40388d3903a604540b991670f1e45640398d7901b20094158821523220d140d9935893bb032c00d80af04ee01cc03a806f1af20a346c882ab22a52316065801b052202ba45fc095042a1d5a451c07500de01c469c8115033a01cc03a806f1af201c469c80d90196009490c820d1b7a0eb41d1860703c236446d28dbb055603ec18584ad1152450c6a488bf19de06ca433c0d9004a0d461a881b2881b00a400d85af279d051603a806f081a05144628867114634ac693807300e201bc25b8ec71a4a35dc69b8db513ba07846ae8ecd1b1e1ac48318db69d9b191415580f725be105c00880171dc53b1e0378025003610ac8d98d2e9d8315ac759c5b30a1214c2695c8c5028a01d40378d2d1b35228e462814500ea01bc4518d9b1b3210a46cf48a3828a23144518d2a9d5b01d40378d5d1ac610a46af4eab80ea01bc7518dad1b7610d46df4ea39b9236d42148dc49d3f10a46be4e799a2210a46854d939b1e10a46c94867918a01bc4338ecd1a41219e462807500de219c693c8a31a4d398e03a80730e2619726e4c42f1b91219e0a288c510cd269621389a49a5701bc77f8d2a9cbf34dc2158d3e90cf219c037842b1d9a34926b2c4f10161219e03788671a5d27760cc8d3c918b277421c88c5028a01d49e9807511463b3a694c30b11293476389854e9a330a0405249dd80ea0514462902311463b02462c14500ea4f4c0a2842d086623140cc8ec6918b0514216843325923b1a19fc5c110c2)) (q (ReplayFast.packedGroup 6 0x239c014801b0aa2101a147c2111dc5019614d8431004e019414d842710ce103414789b91ce10a3e2188f4e80cb34f47a740278536051443382d5004e0a3c032819d02e204547a781d301f217ac7044065833a01bc3ab89a50eae109c0ce817100de384c23980650d6222fc0e18d611ace35a425883bf0c8a20ba461d3710be522fe039806f24d90196039806f24da010c050811500de070c6ab8d61272e0aac25883bf118607640ef8d431ab6019440e84170c8a359a032c06f00ca009445f93951aa9230e03281c300860284048811500de00948a28e49061622fc6ad8d55272a47423abc19d02e20454039806f0eae3b346878d011a06025c2588d9d1896341a3abc19d02e20454039806f1b8235f46b184b1077e074c8b38797104a105c3228dc4851f009c213802900360a3c2ab8402851f109c013828f05aa219c0ce814500de12443ab88c3134b070c6b148c3828a0b54433819d03863d3a3abc2d5053601bc688842f1a2918062c281b4851f1224709402785aa219c0ce81450536109c06e80cb00de36a414780270eae180427f848d1a4e109c06e80cb09fe1234037842b03863452460c6d70da6153a300c171033a23043ab8601022a17ec2b388c319be26941cd86f31a55337e037848d19be12dc0e18d1299bf01bc66f81c31a0d337e08a807300de070c6818d051a25230e0e9807300de35dc6c78db3055603dc25b91228eaf01bc6ae842b19bd180608a842700de18041dd842b0eae030c05e918f22ce1e544058cff1a5a230c6b34d2d80de3652461c07300de230c6c04cff80de36aa461c0dd01b2032c037802506163cec10083450bce070c0de81b309fe123467f4601822a109c06e80cb00de35746c781d301ee463c10085e7038634d427f402785360b5414788c11b52219c0ce8171028a0454039806f00ca009c30084b1077e1d5c6bb8d5d1b1e368c15581d301ee487a3abc11500e601bc032804b1186354c6ab8d5b0556077c958830b228a1e3c9cb8757117e08446aa91a11aa1230e025811500e601bc03281d3118636346b892b106160adc3c791450eae22fc07582111b06341c8d08d6a91870454039806f118635d415689b491870454625460180de230a013c29b05aa0a3c4608867033a05c40a2811500e601bc03280270c0235846bd8daf03a60eec0258e490eae22fc1088d871ada34b49af81bd1a9534b614881c31a1d1806433839b0c01312e0e98d2c936b074c4da48c5846a18ea300c29b10ce0b5414788c11b5206740b88145084e0374065806f118a180427f84a30b5a4a748e846018c02159c625873a9a4f070c6854c4b80de1bcc62984a313492316258811500e601bc46285fb1a56315c6238c4b189a34160f08d2c918b109c06e80cb09fe12644624cdf80de359a462c06f19be1cea460cd05012e01bc460848d118736bc2158dc29183231421380dd019601bc27f88c10ace34ac46183d718a53416048806f1a1610ac68a48c58126024404a80d900de00944628cff1a0a0d540d948c58126025c065806f00360d44058848d1a950a3e16a829b00de23141478091012639e41a88d4d0852351a147c8c505360b54705806f10ce067475681d302e2051408a80651c92364c6d8828f0776012c45f428f80de01946d88d890776012c3ab82111ade0a3c69348c585360b54705806f1b52219c0ce8ead03a605c40a2811500ca364c6d883bb0096392c72488bf0eae070c6c482111cf223146b74e4b80de02540498d891a9a0cec35b83b30d2e45f2724c78f22cd364e14d82d500de36a46c98867033a3ab40b88145022a17ac07b81d31c1136a614d82d5028a219c6d48eaa9c1701cc0378e9f1aed36a60ce842701ba032c0378cdf1c161ce43008da909fe4a7424c91d09c1701bc66f928e9aff06cc8e84cdf98b210ac62942d590ce067414d842d0866337c6bf82d51d9a3e8216acd7f053610cc433819d00e63e2c6bf8cdf053610cc2168867033a0b547d08d9d884e26e47098495251d0b566bf8867033a0a6c0a282d501d203cc70542d5833a05c416a8d9c9c2703740658029003613fc2b384029b3b10cc7c942d58866457c15587730fc60b547098277022a457c3b5913f256210cc013827b03823d1c7ce935f1f1d35fe66f829b086610b40a2842701ba032c6bf860109fe125424c8d909aff337c14d8433085a05140b88867084e03740658d7f0f86367427f84731c923b342468e4b0d62413c82a84b1077e4fa2417c2b9105d392e76690129c9310cc2168d91084e1f0c21989b903864a3c71a4d9d8052006c2b38d651b2213c42014d918386392a6b2c0cb003635926bfccdf053610cc2168145084e15740398d7f0386389a6bfc0dd019613fc03984971fdd337e14d843308620514433819d02e201cc6bf8d911fea1f0c213842d0862337c219928f2035364621884331f5535fe14d8867086610c40ce8fab053610cc2188145084e35fc6c881c31cad35fe14d8431085a051406c80251afe16b40da81bd1edd35fe14d842d08620514065801b0162070c7244cdf9372337a6a2c5a10be534d62468d0a9a5b0aac4dac0f72245229636e86e50671219e0a2813110ce26d40b8806f053601c44528d35086234b46bf48a580de219c0a2817502e204c44da8d2d114a367a696c6071a792296433814502ea3f1a433c06f1d8e) (q (ReplayFast.packedGroup 6 0x420e1168306879f00d401183ce890b028c242506389ee1aca82dc6f1135d09fe116827ea0ab4d14399504b8dae162a824c36905ea0df41b05047a0fa0a1a462c0a3114e20d424243cf879e0f0c462504189e23e82607c5a50b42169c607503b80b202c281bc5a71829406643a88770fde212480c83049353198c4d4501b853a0a8402c80b102061aea80cc6cf0a45397e99f8e5ea02f04f44b78f149d5b12f475650138dbe2742808c7ed0fde212439986c70a45403e3888750a00f370c2914ff9827a3d3a7fac6ef25c93f1e9a185249e9f25bc7a74d479a8e1d427dcd0bd06be07bc0da4fb3a15e18b27d6c2eb24a93e8617186ba9f3f183c7cec7130dcd3e6e8c0830305d62e6a7cbc66715d93c5678a90e69f2707fc4614f918e1e1b9a7c7c36d1d552e3637486eb1719268601389a09f1b06a49734f8b821202227c4c13106053dbe27780e49edb04e4181471f82721c7a7b3c72b0dde4f127b1d18121ea46127b0c3cf078618da7adc90b21d21d0a7a9c3331ea307b409281b49e9f439c6e4c8910fce21146e44f4b90d217ca7a3c563028d3cee9a185229e370e441994eb19d62348278ad3e511213c4e01b82fd1e1f14543734eff8a2a05ac9984ee982d63b9628a812e9dbb16ec9ed4edb8d0e1aca766c0fb0f013b1e09b871e9d6f008c11d4ead89921ada755c6f10e753a8e8668720915f22bc87349df93be41b274fc2eb027a4fb48364e89846618ea740d0d7060539e60f280e49ce301a48a44e638e4e21ac72fc8912309250e01389429c97224438d4e49827a0c1a709ceb51d0217a475b4e0b889e0682700c13d1beb149442583069bd71c143a84dc98a42370e36783029b7b1cac979440b8dda04f42054db38e4e1be49724da9a3121c826d1c6f90dfa2d326cec0f51d1123962d388e49b2b1c049ab4d9383b645c20a2c6630289364607a8f4a9b1f02447004d8d81f60b626c3c06b2731360e07a937a9aff0784965437b85660dea6bdc2b723253466257917899bf134466f4045808a34626bbc4331b9135d60ee8dea920716b448149a78dea269a6b8c4b9273935be160938e9adb165498a426185660982458c0f9116135ae07b92229ad312c445648ab83c622aa693c2211a4d11662548458917f07c445f460183e218026b2c2cd26e935862cb9312913f01a444f488781d2221a4e8c3692189013e02789d09abb0b148414d5b8c8e1d7a6abc093012a4b9a6aac4cf1aa70b240724d51a1b20c0a6a5c7271111351e36f835e9a8708b41434d3d842e094a69ac2f5066134ce1c48e0c9a630afc12c4d2d8062007c11d481f903e000c00892bc9a4f0c5412b4d138022103a125cfb3049534460bb86889a0f03cc3af4d05a23601f2681c1030169340613c921c8ebf3ecc3af4cff899e07dc3a585e493b708544ed4cfd80ba052a66fc43119dd312e38a860f0cb127960e18d2e937f0f7c1ed8ab09373063c2288e7e9367084415b8246934b03f495c4239843208e2476c50b0b1523ae0f8814c91cf166c87c461b8c3600da46dc6f922061d0222cc3bd08ea1162466c39906d20d92026c04d086a189c1f148bf898e16142f248b9824a45ca433c61d08d219da3e1c02302851ece38986588f3f09bc14e45eb857e0952206c79f03550d4602d80ae8537456c20741458df618344d9871a8053191c76e402780e201bc0138867053603640658351005205149aa8d32828b10cc03881451b7a3bb20a2c43100e2036406593551dd500a6013829b028a17ac219802900e21032014c42d086601c40148ecd1e3517ae013814500e201bc3d9806f004e01c414d85eb00de01c47668e5e8f67070c67e440d838637d21a8c0270536051420683510866181c0388eed086610b403881c31e3601c47668df486a31034303807100de009c0a28c451a6634ac1a887b319f90d46038806f06a234c23d9c07100de009c20686070f6634ca206c027081a01c403785eb9f5a34ea206c29b004e00a603884312109009e14d840d085a10c4219802920a2219c6de8027028a10340ba88b9053610cc2168029022a04c421380dd019601cc2f584ff1d6615ac06d8fa11fde078425b80f10f86448c80982b90d6241523abc5b30a6117ae0a2840d053610cc21680291f4235946c8440d828a0a6c4338027005210340b985eb0aa226da2f5c131084e037406c80cb0bd615ac28485310b66083427f8eac8bd701bc2aa80db1d4616dc26888cd1cc6239a206c029004e0514213840d0eae15ac06d85eb0b6e23323abc13101b2032c03780250036142429885b30b5608340da80b123a117ae03785551cc6236c476863711d60f6c3328db4881b009c2a8840c80cb165c281851e80530194213802710ce0a6c0a280dd019601cc03787570bd605d445f80290aaa26944dc8d531ac619144f689e507f2154427f49b98aa234f24d2c175084e00a429589b901b2032c037802500361cec4d283a906d202c46bf49a5884e05d4014852700ea01c403784730e2615442a78d3d1ac612249688d60805300a400d8407276a239e039806f117e239c3228d7d1b7a354a473c9bf0272255a45fc06f1b8a36f46b3482f86da4c923abc14502e617ae01388c6881b26dc0a242d58e8241cc8734065804e0514014801b00ca05cc2f588e726ba009c0a282d507f226da16ac14500ca05cc01384270bd6) (ReplayFast.packedGroup 6 0x234a4ccc6f721ce22443f38027121626dc2b08998a93b16942924f8982ea05cc6b346d18fce1cac17686d110d6164c7c4549b8d2e4c7aa4cc2e30d69516e03a807300e21c54a2d86e306714bbe1b592eea92f1954a094d91895636426c6c2af1b190dee0ed837a9db305cc76c50578b6e415a614c5a518511e7e1b5879e808b03b402249e38b52278a5c6c6ef171905460348150a23b0aec88e530b80d64c2a8a2c06922894b060ea92c0a68f01a49a35495886e010403e54938f821dc403d800704914af60bb8d91086242cc0ab8015000a4af2a48c0932249523e02990f092f71bac4bd53518bda4d448754fc78dda3f1a2ccc5990eb951e62d49478a91b0144043548b827a4602a44c05f080517562ea8608a90f04348bb548591ce43648c05483841651eaa40c2ed28ff04d470152ff8d464bfa86fc59b0a0604dc29090df11cd51f6161938aa8f70e341c580e4a8f3172c30454778b761d12a3ac9c506fa0a2c1d9547380aa022aa38c099013e128aa37c09b013e163aa36c16b066951aea0b9424863b0c7437354698dca4cbaa33c6a10d71519636e86df025d518e30983ef0c6d518631e86390c26100aa2fc6530dcd517625e84fea8b71c5432e54598c2a18e29e7c717279d356634d944f0d6d278e2e3930292fb25f46ac89e31a413fde34a86789e1f1c4c7874fb1813602741b2425f9fee097c7d85445813e51121b0c1f706c1515e2ce85f2a8ab199c57a5453a82e2636288898ca8a348542c6544f857a0b0c33c544d8c22338c34a93870cf1512e15e8274a7a703349e9541f8c2218e4a0f944980c218da9ebc6e304364f5aa23c1ed024a05ba96cc03125b151161e18036a8871ba4731468f8d1e203c406544185c60a9282bc4b320ad0f361e684708adf1fec445856f069550fe0b290fb265e50f61658254a877132c21254398c224c7c33e8219284550de94b8e5b0d7150d635d94190d6950ce2dd8ae0a8631c54a0b86e6a85f2e4c6fa8c38a85b1a14144542b866a04a43735429885e10ec6cd54278a6614ec85554258e2e3c3aa11c67d28431a6c13a541f8c2219f48cf8638a82f0bdca0b50f39dfe43cc4d3522f80b648baa0ec3170dcd506e2a185370dcd506626184fea82f0be401b5415898213fa482c0271209504e1668254a0e71be483942d58df20b529f5c06b27d550460c58953065d503e38b851505f21b9aa06c5b711b5502e0b181f8a1f71c5c87d540997ba45fc5bd540782ca0cba6dec6ef1b79207e036881ea80b017c0a4540382da4cc2091c12102461b9a1e8c51307a1364e7379184922308546c943818ba205b42a7437f86fe0e02438c7130cb51f4e4888300850b08b443887d305094d7e116935e97df0f7c5f745cf8b9e26aaa00c22d14d52fbe1ed8bee89e7174c3a944e389e6138c07253ffa1aa0eda68fcd1f0c59186e38986e70c32186a9fec3eb0a6149a60309268a7d31a0c9f447b790821eda87bc891111e213c83890f70ae94fee07c8780915f1be445753e98dd608b43ae887190e2435c183830102621b349f485309f3b144c30c8f9ca7f303ec26d469d8d3a26ac35a92810d652b9e3318ae6a7ef212c29153cda79a1f929fac22d15093db61758f6ca7e708b453b53ed80ba48d29f4c3d30c6147068e085ee9edf16742ca8bf289c313847b7523f80ea48fa9f1c05702914f7e1758f3ca7bb04e48d953d78c6e4f560308234a0e7439c8398742a7a7038427f4f918a263e4220cc51308320f426d9c6e91b654f3e28986e6a79b1fd42ba4f3d82723cf447953c791ae18da87fc06121fe100a9e2c60f0c754f0e19d9322a77f10743d953b58b6e1d42867d0cf21cd4bde0b291b69a6b0df469a52e5804200d420151898de64622361d2f70fde0c0436486c325c94e7628193c2a73309740508286a72f4dec1af4bbf8df21bf437d8bbe9b531ba46d4538f86c20d8c04e937b85f60bf401b50ad8dde42b2809d01326e94bde44d92f6a6eb0e0c3a853718df2380a6e1cdc30ae934d638b8d349f1314043678f890a614dae1159162a6d342ac11a4ff58dfa3fd29aad355039904ee0ff813a9d033a0435e86c91c054d7e8c29359a1022244366923a9a3f1b0c68f535783fe071a9aac6ef0f561ebc86b87330d920c0a9a2c68302894d0e341926ca63b08b45375315857e1ad24bbd0d712ed49b6116926ca62704040574b7d8b42166c5be4e818dd23a025dccbbb0b2a2ee2979c6f50b6626ba968c6e925c94b2e26a85eca59308b4536471d8dd21c7295fc6e306bd461e8c390e6a5730bd44d34d5185d604d46a881ca9d033fd43ae86c31d01309637c86fb18494abe30a82310c7130762d085a71839307e2d085a7183d4a762d085a716d122d62d5850b00c2017429848518b76214445a8d6d21ef43dc0d1931ca4db1bbc82a525d845a2b4a614c59b0b4230a292ad0cf230925ee341886a90eb25ec43a524b82721482918c061080d487e1ef933ea43b04e47a74ff98b4a3fe28eac1371461474636f86e30cb146ce79e8524a34f21ec41151a185d61c0c368519b8df62d228c9d19b0d75463e38a8334a3131c5c9e651798dda4efa8b8c22d1f5b3eb48365153828e31aa8a4c4f10c11440e27686b2a1f313c435950f58e0a1d32874c4d10d0e1ada866c059016d431634382d10d7142be116908585d60c02750cea10e65))))) (q (q (q (ReplayFast.packedGroup 6 0x7d40f88da51a7222a46a4429381b61acc34c91930d76247c9c5869521ba1bc4677843b1f4a03c4149873b0a5617d43858ff11346179467f81cf03ea410c6888f20934716b42be84011eea4bd489081bf1c9d266e247857b26490a4e21d8cef0aaa1ce406d86b30d32464c35d891f27163e944cd840121ea101c1e383c3094219f414989a2a1eb017c02d8ecb0386393a4d1c401080e0f0c98984a0847b101c01a823c93371bc497a806113361aec9e492f49337509c97a470ba75a4bd4385825b004200d4203470b8de21c2c39282551a4e008493c40db8ab6006e86e801b01b616dc489807500e2009c4d185bb0a9e14444cd50dd9e821a5c86e90f50d6616dc2fd80da923f38c448f5531813e027404d836306ce1ce4372858ea9cb04f4a725451826e148248fc09d1fee247c49253378dfe4cda7d8c0d701a6027c04d94509d2709f413d8e9290fb0da47d8466d807619b4a60887d0ee954be2198ceea39b34ac35d4f45a2b625aa71dd1cd1c7527667a289d8aa5b37443138ddc924b54b46e38924aa5b3d0406a80d3013a026ca7e86e3119a5492a95c555080d54a62978406aa4f456c20855258ec6548e04e809b06d20d8aa90c5110b21547e01a803305fd5476019851725ae52ac2c4551b806e06c49c7551988c617242c450bd8c2200cc13782fd25f249c485e84c9036211c2744c3ff1d11545e137836b0f3e0a8c08080b0aa2b176492455138b4221aa8cac28d0f7528ce8ca88869443288409e8a32a47721bc91d86cd0c5d544634086be82b304540ac550f8dfa4edc842550d89224b52a85d31d15c954263668300a4bb497437a8a6aa4bb1bcc37a925c94af070c6314a2f94ae04f45175507a39625aaa70c68329c1541613789c4a13312ac84c896aaa0712442045501892e4b52a7fc1df1da93a0e3068e82a92b03d4a4a45e18bc24a22a7ec09d013e19f2a7dc055245953e637986f5245953de07084c1214d05fe36c87371f6205faa7ad47d0d6553ce09e8a84a9e313ec35d54ef8d421ad2888c0fb222153b638a8338a9d71c04393837121f9437634b86b321ba1ad2a74cd1f1a621ad2a73c1e523d153962d290aca9c74b5c4758588a9c308b435f533fa67e392aa6fc6a71a655376082820ca8d751ac01b547d899e51f22f1c70f0bc61d4272fc3d70b461a043348e5e86c307c41b0470d8e1a1a9c32d54db8a220f32a6cc06701e60aa48fe4ded8a6e37b2a6bd20f23614d7e37c868326bd535637a85ab0e75437687a928121b940f62dd903ca9a716a40da54d180b24d2aa67c37105e60d22a66c26f06c60d7c371812b0c0219f2513c6ed0dde289a7fbc6171fed532e246805726955326278929ea98f1a5496154c5813a0b24a4354c3856e09326adc4b91ab55306074807ea97f075407c878a9e8709740d1834706c62f6a707d47b0ea1381637685a510d5261e4c381c1037a383a4c3ce0503863d0a4a0c941130d52f60118088a97739dc0df8e84a9732bbc545822d14e952de12c825506421d92a5ac031028552ce9d38274a64b131c70a4ebfa74e434a75dc5af26490e761ce873a9a47348c75d84331d7d52c601d807ca94f007ca5354af85e60d2aa56d1ef138a0d0aa55c1f1036552a604a80931bf9444615791111b190b4e109827905a5529e01984048f1b074ca52878d02a952960b98dd8a9470aa416c522582124892a50c21f058a094aa4fd2df08224ee60088017047d4ed625d84af0bd90c46034806b06214e4623592d6a6b316a42e5858a9a3f0b3412c46bfa6b21afc68f5359a6b21c6a7a7c5a51e9d461e8c3941721f549b625484da847b018411e51c58b4a46be09b8524a30f1864210865ca29b1bac9dc86bf0d7a3eca7fac4c708e139f630b865a9cc73ab434c86769cbb080c1c383b49a0f1a1c97549f186d20d8c1d981e5290d27b637485a71cc527061b691ae936f0184a2249a18556341a4cfc1e5013604348a6499d841a16c494c499980ce471247ac09d01320a7c47a404d88ea01324cbc1e11da91dde084806f03ee1dda4bfc09d058a03924b5c4b1077e103a4b2c275044e19da4aec1250c0106260f38189041925660f0815c92af040c25e848d0162008c23849498c2219e24a1c6970cf123b62d588ec92730dbc9da493381e601fa477c77100f9234e2ce8f4e919f167c43548bb88aa19da42ec13d12151416176834a8487202c42e40dd885a414200dc01b01ba1c242a989a081bb006c389802701ba154c4cf40dd8e2e006c12180270dee154c4b282eb0a0a037475981311c05037600d87170e1e090c28280270aa625944d1891301ba032c27f89970b3e22ec39380270db61a14936863713391416013870f0aa6268c393871712ca244c36980dd0196141427f89970b3e3fd44cb868511773e84499450587a6009c1fc85b3133a051434190bb1265090e2a9894282a316748c3401b8e1e1c4c38b870902a227b44ac897f122627c44e080d9019601d40398071004a006c4d0856111de052409c820d121607fc3f28e5d1d0e39f4838864706164e420a8c70f0e261c5c37b88d3127225744ab90e71286224444c8561108a1e6c43480250036052446789131292167445d80d9019601cc10689b70a42149487181ff0a0a16f42f9817b02fa39f402080f5048a090c0a848d392261c5c013899912ca25ac2b0859d243a) (ReplayFast.packedGroup 6 0x3fc4a9ecdd72a770eb46ec553981f6137aa9bc431085233eca9ad09f1bb954ce04b8de1012a37547f886731bd154ae18f8dd8aa4b12e420a55038c823774a96842b26c6469e8d3866aa9f334f46e85451a9424f8618c8dd8a7930efc1de8ddf1bba110c6865327812a4f82992c53d1b954c4e7f88de69f9f3f3c41d5311833e376294ac0fb057210c46ad526d83d637928ffc0f703ae46428eac91f1bcd1dde25884ab1bc2378c04f8776a08712246ee49cda08637544e69140a087132c0fb806f26de04146e781d32085464632182ab21ea003c12489cd939a1f1287ac2ab00d61e2469cc85f0d19023e321808f1a7143766e5908d8a923792047c003001e023a828c097095247b2821c5491b95408e7bb8dd89fe33634320842f09561f7c7e7d15b08293eae0c88dd89f4f0b3c3a58bfe9eef3ddc6e7911f024a37340ed8f7b8746376a7bbc1d11b9a3dbe0c894469edb0e846ed4f25811a3b5e0c68dd89da7191c1dd84b9082d3b3e1098279045e4644282d3270a093b1607292ff23fe4a226dcc53f1b71151e2a285470ec9395e8368bbc9b8306e40fc4db98a6a1b9a52cc29314b136d62a686e69b57505c9974a19943204d409b8b009433286409e8a109b4f4e047624da59b4a3b4c23c8de29b4b11fc23a8de09b130d1c1324d7d87764d8a6bcd14b1db131d6011842498cf319c0e18c749acf359c26d4d4f80b61bcc37a8d4e9acf236441c4d5f80be052a6a7c3c32a05353602b814a9a7711d49364d39857247b2691c171028d34564fc813d14051dfe3bf84da99df10e46684c0b80b653e2603c6951cf92e76891934710c700542074605a9423fda2fbc60523a517c60f8857d036d0a4e09e91d481b74f5c11b40b3a1ba02cc37885f10bee1c2439d85330e4a130406d8dc710c61ad4a4c810f07420a4c16f9415091619dc33d86e306c22592431c6f10bee1c2439d84c10d361ac443185db0afa16b48e983b307322ffc2bd8b9c97ff1b8c33888cc973b1b9c1ab867c90c7423467f83b28ae7140c98885728be32ffc34a85390d0e02cc384872517fa2e742fd855509a216dc86e85631b8e0e6c1b48c0b0be2283c5058a0313f627f437f85a5180d17c60ff85f110ca218c3f3907119de2a7c56c8f6d151933be3a086ff0e022a6a605cab7152e2b445538aeb29e60dc46914c0786e24d42602c5e51f6203925ffc7090e4a0e9c35a4bfd833e48925fcc12b03652e7638487250aaa06640a34a47821252324f2c6ef11c909fe340827e924b513c44fc69b0d690b96393872b179902ce2ad80b28527371ca9290d4816702cc2db85630aaa0b9486e829318162ff46028a4b026e438c385d0ed11e50a4e35986950d0e227c1498a43180e2ffc37f85030b2e1d04459884528a10a4e35986950d0e3dbc1498a4714821bfc2818741116622dc422884f10d2148444081bd0bdd0a4e38582930e81227e5fc8bf5147e1bfc3a0870b916e21a487142e58e3224942ed86bb0d661a6406d90d485271bfc3808dc7173902ce35d8cef1a721acc8c986bb0d2a14e41498cef01660b94219842f113e07dc0f88da71a9a15543858d7d0c8a0adc1858a2b0f2a1e5c88b882513b6093c6c480170ce6105c2588dc0913f1acc34a8539052602cc172842f08661aec6778d790d32464c06d90dd0de2155407291eb0e1604046be86450ab636942f280610ada4bd49d0840108d63702059c53d0a720a4c0598433085e34ea059c53d0a720a4c05984311a7d0b9606d86b30d32464c35d8539052633bc6bc938b016610c46b390dd0de2227c6d590a503ee0b9408085551a2a369402f89e4913f1acc34a8539052602cc2188cef0d76464c44f830b1b02357c6d0489f8a720a4c05984311b421aec35986950a720a4c06d8699232633bc6bc938b016610c46b381d301f212ac03690dd0de2357c6c082b71152353c0f8855501ca47ac0808d151b4a024402f915d1a5e452c44f40b381b61acc34c91930d7633bc6bc938b0de23eac81c8db5214e42940f88f7b037e395c02d80b29b6b1aec35980db0d32464c6778d7927163eac86e86f1019a0b9408085551cae369402f81c31dad33be29c829319de35dc6a49051085a37126a4c431085236d2677c6bb0a720a4c2fa8cef207210a48144cef885610bc81345f5820e067c04642938526036c359869923261aec2fa8dbf19de35e486e8d4923d615546bc80e5020239449c58fa70de2369402f81c31d9d36966d292f5284e08d26d2c401080e0f0c8518d850bc935e600e802f1c6254aa6a4c29320be17d46df80f519de1acc34a91930d761bc40fa81f703d607c479290451f4e3ddc0bb90311abe3fcc15b830b1a924a540308fce9abf1bc43858527296d35267d38d49037e39426a4c0cd01672704947849b016517d614986bb020e02340cf903085271aec14989a30bea34e60838d0d80aa02222fac19f0be9268e083808c8beb408c21a902e8527036c359869923261aec48f938b0d2a43741498dbb1abe10d46d685f50ab603e42f281f10aaa35243858d79134612a46dc8e291a1917d686e86bb0d66464c34c86951b76036c9c58d5f0bea34e42c281f123d6429c08085550942507c2004d39a42611ac3378555133723ec20045f581f214ac2fa899b0e1636e46bc84a9134616b42be84011a924bd48908d0d837e34324d1c5e519fe)) (q (ReplayFast.packedGroup 6 0x104a111c85b104101e66f38dd927621a1c06f837b1ba601e46e5831f04a6096411185410f654ec625c84bb1bbe349e29c8de486f7190c15c81cf06f6372c0f38dcf01e2023c219887f8a82377a1bdc2b902ee373c0f581e91bca376c185824d0f8a203c88e407982ee373c0f48ddb03d6379439f84bb1bb21a1c034837b01ea01e46f18de70ea6349c9d8887f22b6105455f84451bbd0dee0f48ddb057607ac6f2873f097607946e68093039e037c8fe878b1012203c348863f04b24ecc184837b1ba94ec60f48ddb057607ac6f2873f09761a44693c0df18b618fc32082551a4e377c1118db8a3770c2406f82530446096434387770f6545560e782bb09724d1c73880951b1300446ea84170c7e4eca3e3cde70233455408c8de919f603c46ed81cf01be019c8dd83092212374401f8d1f04a6528403d8655041e37543b591691bbe0accaa787c7096e37940f88d891b9946ee67d80f1039e46ec6e8803f2ae601ea8ddc1191bd233ec0788ddb2762377c21991bb010637943b581f1227e496e8e18dcca2ab04646f48cfb01e2376c0e780df1bae0ab4882830924b64552882ccfb1bb60ab40788d3d1ba200fca6b82791baa41e48358ddf0c7e19cc9698de0823333ec0788ddb039e037cac081191b9a07c46f2873f220a375c88a8d6b06121f7c69e916923623742882ccfb01e204646e681f12b02379425d957f061244246e891052b07528404a8dd4aaff376c6f2873f09761a1c07881cf22aa217c88e863f0ea64eb449391051ba14456078911506f14ec606f8655274546ee07881cf086612dc40f92bd05760ab46f18de90f0b1ac46eb4119ab02073c67d80930232377c32084b9237504660fd814f034607e462d85470232560406f8cfb0f0a12bc25a8de31bc255fc1e481cf01be036448f8cfb18b634f418493b11bba01848489445282e193ca1247858232024c0e780df0f09560607080cd01be036467d80bb056a0aec1578dd51bb6375c10f895303e607bc6e78dcb1b9a05dc939957f9ba200fc8fb957d8612094a939d10907224e1a69bc0670572190c11f8829000e34da79ac075123e03949b782a705960b046ea8dd31bae085479a82490f8a203c939557b8572129c26584bf098a1a446f28de31bc210ec07a90510b7e137aab6c0f51331360e15a8de90552375c6c1956caa6754cc31f8d1eaa6702ecabd8dd7221254cc6e8557b855255d2a28c91f2af2376cabd94511ba955e615682bb2af155ee15482b52af3375c6f4810f0986479a125c4330c8a092aabad4a11ba94d8e6e5804d1b9e46e408382bf0612095431f9363225e02240b884272aea382c22884491bba378c6ef83bb09561044abbc8212166056aabac107033e44ba9b1c7151b9601346e791b91bce00e402980552a5a376418c8ddb17fa0cec6ee8de71bc610d40268dcf01f201a4083808d0892377c25583bb26c620748ad88152a9e0f8c6ea8f3f1b4955c60859202aa6b12a41de845aaa0701347f88dd7020e540c02a8d0d1c1644baa81cddd0776540aa5ec3ad1bad494622394bd211501366f381050336489404692511bc611246e88ddf009a54d2920c427087210941e08ddc9e6b247c32286431bbe49046f44d399bd212bc07d863f054e15046e5806903be093c6e982c51baa34e49d2424f83be01a4185800f22ba450c8b58013049d003e006800f1e691d8631f8427083a377c0368760aadf0a9c15f82c11ba6376c10a830b049e1e4c5155325aad608028dcc1d303aa0ca66e583291bb5360e04a86551bbe01b407380d1019a033c0648d8319f6042408295571bc6373c6eb84ab055209e488981d7264a37926c1c6551bbe379c073803f086601fc3b587731b061f8c6eb82a92371360e0878de31b0612ac2578ddf0caa37a26c1c10f1bc600fc31f956f1b06377aab7c10b1b9e039c03380950caa37a415a91051052372c0eb908caadb041c67d810b1b9e043c6f180e7019e55b46e995712ade0952ab9d11b234955c6073810719f6042c6e7956d1ba6033cab98ddf2ae20952ab9c10b1b9e041c67d810f1bc6039c95e557181ce041c67d810b1b9e55b43bb8dd2aadf316c25584ad1bbe151c6f2556d82ee074c3448f6d1bb155ae0b8817702de372aab4c2a904f2535aab3c2cb18b600c409595670dce5094389825aaacf00c4165864d27c2096aab2d12d27c241e48358ddf0c7e558e20a95618866379a84bc4ad212d557e2228de2a26f376489b8dd0aabb042408386baaab7190c6f34ecf80de1ef43e091590f7242cc0ad91670616001408c936d1bb6026c90081ef26de37440728dd505823b3c6eb555980260922aabc06f020e0392aaac4310bf6378aaa9c1d5055a20a2aa8cdcd068a06caaa7c095056645728f9c2ab0562375c8f98dd4aa9b376418f8dd2a6cf48249b3536388224d8c31f86451bd2374ca098021225d4c960e99324aa9717d46ec55498852377402a84272a8f4c4404555458c8a379aaa1c10526fa33eca9b953f807e5502a99c03f25a521ee1d08dd88eef316c11182211b7119ae25b87771bc901361dd95370956103c31383bb103a20540268de1104621eca9b953f2a7613246eb95330cd5550607a807eaa6719046f486451ba60b3403988250eea456c48f84ab00da03ec962953319f6041407281cf03d245741568ddaa34f469c208553f9bd2) (q (ReplayFast.packedGroup 6 0x21c04b938102e2058c6e5930b1bb607bc0fb8dcd0b2237942b88be882b718fc1268ddf00f2378c08c8dd300d6073c070815b100a10949a683c11bc2025c9c0878082b704646e982b7048a376c11f8d1102b520161268ddf0232374c0e784411bce377404780411bd2266414fc095012e34046ea424d8232374c1268dcb03e6376c15b81cf03da373404980791bc6079c6e780f903ea3794035829f19f610c484b429f849a372c402818f053d206e214927e900b01e46f1824d1b9607b46e68093039e04646e9806b03ce373c07c81f31bb60adc0fa8de5084e425a226c427089e379c9278ddc853f0334046424d80f2378c1268dcf01f212ac08c8dd300d6073c06692bd19f611346ed81ef1b9a024c402881b292245748ad8415084e0a7a40dc80500f2378c1268dcf089a376c0fb8de50bd212ac07c81191ba60aac6eb8bfd084e206c20a4bfd80f2378c1268dcf095603e495e954b19f5201608c95451ba5113603c8de3049a373c25580f90232374c15b9545049d093603c8de3095604646e9804d03ca07a467d8dcd1bb603d44544079849a375c03c8cfb08a2552a126cde700f233ec0268dcf0232374c0e782ab01ee20142138447089a377c6ee86450776527c932824c900b04646e982ab1bce01e467d81cf01c20334847808d011248046ee952d02e2008c6e882110c7a2ae42158ddf031e422c6e5863f1d9e092214fc171011908865fe8dd881b342cc0ab40799bce04646e980d901e2373c0f381e503d2372c6e68ddb061601e41108d7b0f2a42cc00391170ee20a7c31f94c280f303640798dd700f21ac46f440d9900a04646e981cf01b2377c3228433293e151615b8ddb047e1514688d11b0105036608c8dd31a22379440281cf1dae378404b80d9047e376c6c3916b1a6e3b8e2a08dca9a6f0adc18582470026450a11fc1e903e6373c0bb8dca81b33b5c6f080970232374c6888de5100a073c06c80d318b634dc6f4911d235246c403d8ddd1ba200e400383c121221c4c29a863f0c961b9c11f8ee326f60ac46eb93871ba9447608c8dd300d6073c3b5911d27353b5e2228ed6a23b0aac3c2408f8572023a76bc3c90232374c070934d216e18fc76b8ddd008210e403f876b226245046ea86170ce6196a76bd34d09124f4c2a886171335201605e93b11bd234446f284b70966377c6f08805084e37b634a934c900b4ec46f480bd1a22379425b8ddf100a1dac2598de1079201fc01c8041088a3774244935d27a5344608c8dd3039e07d40fb81eb1b9634446ed424d818a04646e98645096e09346f281f503ee372c1858dda900b44c489f80c50232374c402863f228209241268dd5002637b46e5830b1bb607a40ab8dce9bdb07d46f284b31a0319cc6f04805a27e02f408c8dd3039e34046ed88051bca07d40f58dcb1a2334446e74d0183d207cc0f78dcf1b964db40ab4805896637843e3c44526991ece07b80f30eef373c0268cfa8a8b073c0f981ef2376372a1bcc0f323610a7e03d808101ea10e42198de31bba42446ef422183ce07946e591351b99056e0f481f303de373c92d8dca823304640ad8cfb2a561eca0adc11901be316c0ad80791bd2376418f82590ca637b20adc15b0232079c6e780f100ce07d46f281f31bb6073c06f807b0ee645a43f1822104a6528410b8dd51ba23404aa78dd7097612b46f486b11bc50886a95811882b7046406f80d901a6316c01f80411ba2377410b825504a61c54193816726cd04660ad81191bd203346f383791bbe190414f822086f31ecc08c80df0eee09549b187150c9e375c6ec8de9055e01346e78309039e316c18c83151bb61b9c6b587db100a0de439f85451bc908866f387b3061201346e781191bd2372c11093631bae03dc8aa8261a7c2376a110c1191bd203340108217225e02240cf84512a06378a0adc1191bd2372c67d807902b61f1a08ccdcb019a037c110825504a60464a4b863f0612377c14f8cfb02ee373c6ec81e503d607a46e6936d1bca376c1308958853f379c0b88dcb009a44bc0468dcf00a6015421394a51bba54b45fe83bb1bc612ac8d34221819a00841109311225d088667d829f1b9e0884936429f82b6372a110c2171ba200fc10f8dd5012a08840e78dcf03ca07a46e683671bb60d1c159829f0d62379c6f1843b01ea12b44cc429f9baa37446eb829f04f22992130c78f0f2e45644128ed7041e085c10f8dd11baa098413c94bc9daf0954a4b863f1bbe379c25b843308291f1e6e781e91bb607ac6f281e51b9a037c3e3825504a6046431f83091bd244d43ca885f22391f1e6e781e91bb607946e68221043e37541b38347040627f20adccfb01e205dc76b8de90232085c6e8803f00f61dac89f87c7039e056a8ddd36d22cd3b5e67d817701e2073c9d891bb1dae000c002803f228a374415782b50f8e375c9398dd49daf05dc8dd80f1039e3b5c03d800d275d3b5e03c8067039e03c48dd91f7221e373415d81ef1bb51ece06f8253019a0084897856101110dee76b912e82b7459c0f7936c8233037c12a8de7292e377c12983090c7e073c066815b06f633ec21981191bca12dca958dcb2aee105208cc1f503ee07ac6e581191b9d0dee6f3912f1cda014c9e2952d1411056e06f825302c2372c6f3830904aa18fc0e7815b0f2e42cc4128771262233ec21980810012) (ReplayFast.packedGroup 6 0x35d23a4c02b004a01e422e80e501ce057c6ed91771ba601ac0928dcd012604a4093878d18b61cf43a4874b0dce37940ee866f1bc212cc3f0c57123fa216c2e2454d8e920cb4466445d88ba45dc0928129047e088c6f184c1097a16446e6823f1bc612f46f084c11bca15c425f8de90cc2374c11f8de3097e377c3238ade88bb057c6ed845d1bb20c6c7bb445d894e45dc6e9806b024a3734049878d0f121e2c42f88310a9a37a422e84c50fc111760928dcd01261e3425391771ba601ac3c588310a9a37846f484a701261e34035878b10621e2442f931f08ba15c46f284cb0fc3377c323868c88bb129c019801f08be11741df83bd08e6377c6ee84410809153625384cd099e13246ef8de51bc215c445642658f7a076e8ac826482bf057c0ed8223024a37348bb8dd3024e04a46b8806b18b6152c37386711221076e0af8223024a3734049878d03b645dc6e9806b024e04a46b8878b10621f843d0811318b637949278de10ae235d41a38dd50ce21b9c22f83bf0a9a377a927cdcd00d619cc488c9111ba935c662d8d711bca12dc2598ddf1bc247ce3378db49ae3316c2a48ddf1ae212c46f04d718cde152c37347e182be088c0928dcd03b645dc6e9806b012604a4093878d006647f46b88de50fc212ac2a48dde8fc300cc093812902be04946e681db01261e348bb8dd300d6088c8fe802b004a01e46b88de50fc2378c3c882d91bad35c662d84ad096e377c953955f1cb5088e012802b00f2039c11f80e50986378a0afc1251b9a45dc6e98025005601e46f4815f01ce08fc0728de3097e130425e8ddf1bca37842b8939f044622aa0afcde9024a37340ed91771ba601ac049878d23da45748ad815f0a82377c7698d711bba109ca39956119f547b60938125097612e46f290c31bbd45dea9591768caf193c32b86e6a047316c3d28de9097218fc0498de70866408c3ad51bb9bc64df40848dcf19f605dc2198082a34f00c412a478d8f1a469c13082f918b60aec1598de91baa19c4a1251a78f1a0a9c8bbc03104a545566ba8de091c310c4aa48cfa917335fc6e547a58c9a517a3c6cdd30562375415b8ddb22aa0d6c019802b004a007c9bd82b91bd200c462d86710f1a379428a8f130a9604ba3c6cdd30562375415c8de90ce6378415b8ddb22aa0d6c6e683450556375c015878d004a35bc6e788b91bc6031406081130bd215c46ba88e10f4945566e982ab1bae01e401582a70f1a0adc6ed802501ca0ac46ea803105c2434a3c6c0251ba622e46f182b11baa0aac6eb82b71bb60ae46f480bb054e044c03c8c5b099e37948aa917707320e9418482f91b9e0e8433885e928560cb43c68dcaa2ef0ae46f484c91bc213346ef83bf099e37941588dd5056e376c0628113068a0d6c6e685711aea1e94418845ea2ab0ae43568de891730ae46f48079098647ca40ec74d0db619da24fc2a7095a01e445c831b22e6373408985411bbe10c424f8de10ae225ac40e88210f3a216c6ba85c5068a1cf41cc449f893e44d61d08dd6893f0abc154849f1bd144761d18dcea22b078c7bb831b1bb5425e0eb9096a117190c15c82490f8a2104407957a9e4b12bc25c84b51bc6377c6f0809f11393b5e39e8dcf03a60c24064807900ee05dc0888dd90632376cabc9114911b077c8b48069047e553c6ea876b225a053c006801510520adc1568dd31bae3b5c67d93b30c7e19544468dde9daf087c9b194a09d9f077c0bb8d7b2ae608fc738c54500f935ee0ef8069047e000c0048005007e05546e8879722964eb4412863f111a377c32a8de9095e0aec8ae4d379bbe34dc3208de69a6f377c1dd84ab084e34462088d05a2b620ec4584bfd9bba377c1dd84ab00da027c213823f00f2131c5fe8de92a76373c682806f020e555c8f391ef0582374c6ea8ddb0c8e0754a93954e9a0b13442294bfd898e134403c82c32aae114a402c4d908e617d484a4777899a01e416191d52aad17d62b685c0849b0b0c8bb41f5a68e103a08cc079054e0abcaab8dd6817f445c4ed407983ea17d467d80bf084e01e46f180cd023205c404380551bba10d46f341198bea33ec05f8427019a04647928dca823301e46f184ad0bea33ec0268dcf017e109c11f824d1bbe04646e9877703de376c15b830b100a18fc9a68de1012e39c23bbc5f519f602fc21381191ba61ddc155954b1bad1dde6e680791bc612b411f94908beb02fc03c8de30a8b10ec6f340bf80f2378c05f84ad03eb3794126815b8a72377a05fc0791bc608fc0e7815b0eee373c2a28cfb03ea376c0f981ef03ee372c9b68de5017e459c3cb828f908222c205fc0bf00f2378c11f824d1bbe04646e981cf019a05c4a528449270617d46e8828f1bad07d603c8de3047e056c05f87771b9e04646e9806b039e0adc4028dcb03ea425c6f248058232374c03c8de3047e0adc12740bf80f2378c11f81191ba6024c05f8dcd03da07bc6e5824f1bb515163bb8dcf00f2378c11f81191ba615140498003001a37340f681ef1b96376c0bb8d052561151603c8de3047e056c08c8dd3039e15148f6477780f2378c11f815b0232374c0e7804d03ca07a467d8dcd1bb6024c15b91ec847f03d407c877682b718fc1268ddf02b633ec224823e893f19cc6ea423f809a373c1268ddf00f2378c08c8dd301c20334212934d00460f041e58de1093e)))) (q (q (ReplayFast.packedGroup 6 0x378c26084bd1bca35fc6f0408f8062023c16c87b30bd6375a16cc1a3011e0b64018836708390b660078ddf005200c425c8de9059a0b6412d408f8062023c165854da7c2094a047c08f1bcd152e25c841d8052372c04981d902261e348a1408f8346003c6ef80291b9600940158079011e0b34111841d094e12ac0728de326fa46ec08781091b9e1dac6eb8cfb227e470c0bb830922091076014800f0346023c16682231b96076404980690f1a47f4859854b1455023ea3291d10cb21b84097400f801e00a46e5854d1ba60c2c6ed8dd9011e074c88e408f8a9a374c0148dcb001e0c2c6ed8dd9226a00a46e5800f1bb20c2c6ed841d19f6023c31f878d02261ecc1d18dcf02ee48e4a49460585820b1c6eb8dd50f664c9a2a6c54d001e0c240148dcb00d200c48c594a104a6375c6ea82cb0f66376c0ef93a50fc6528a20ec08f083a007caa3454d8c0a15346ed4605811e003c18480291b960c2c3028dd28a9b153467d84a7011e009403c955d26de3fda2a6c00f061200a46e580310d2605dc9d88dd91b9e37a46b2854c8d2702f4061808f0c7e00a46e5878d0226459c85994931ba6195e32a93b11bd10cde0148dcb004a00ac03c8656811f00cc0478425066e557a32bd281021e376c8f3830b1ba50cde693823f0066023c21280291b9607842568337089233ea19bc033011e109421380291b961e34089833722ce448c859800311dd0cde00783090052372c0bb8dd91b9e0cdc2a6cdd306163dea19bc03104ad023e00783090052372c3c68113003e00c407180d1094e132c26284bf099a096c6f28de11bc637a46e981e1012e08fc1858ddb1bb2448c0b8808f010e0e8c67d81771b9d023e2138449011e33ea007c0291b961e34089800f094e132c26284bf1bca37846f181e1012e08fc8a1400f803e0cdc0078de30a9a3e2c67d454d8a9a375c0078de300660cdc28a84250052372c08980790a7237940f0815d2166195c0b881771b9e4df46db46578f6618fc0148dcb0f1a316ca498dd30cae19540958de91b9a12eca48454d801e378c0198337084a009403c810f23de3fda007cd27047e00cc19b84250c7e14540148dcb0f1a044c62d81e1095a450c049800f1b9a374c0958656866f1a4c8598771089233ec3c98dd3066e375c22081db83b6377219bc03100f20cdc15f854c8f27112467d869321661dc43ca9117084e1e343a987931bae02f419b4793884e1e34003c00700fd1d4e4998007800e091a349c0291b961a4c0f08d268d2700a46e5811302b90cde0148dcb00d21e3408980330d260afc16082bd1ba6376c6ea81df012a0cdc8ae823f1bc61114212863f13ae1d263c989da8d2700a46e5878d02260094015807901ca2274aab80e70216378c67d8dcf02ee074c0aa91452166000c3b88e708a9b3c946f4865504a9152e018957c86f71e34089803122860d9e184825685b30be4772426599f6076e9628de682bf1e8c40592a280531e340898c5b024a049c0948dcd0126057c16c80291bd20b0c16782c9059a375c6ed8dd51ba61ecc1a3806b03b6377c2a48de523e637846ba84b32251076e0af80291bd20b346e981db0592375410a878d2a8a09220edc15f005237a41668dd3024a37341678ddb059237541a382150f1a0992014c15f06f6375c15e82bf1baa374c0ed87bd005218fc8a0402983b61ef40af837b1bae0afc6e982bd1baa08541b380291bbd0d9e0af837b1bae0afc6e981251b9a0b046ed82bd1baa0d1c09383670d0e430c3a98de51bce1cfc3218be483b704946e6815f06f6375c1608ddb057a37541a382bf1ba608543c681da86f704a4093803118b6152c6e9837b1bbe195c0b5825686f7152c6e987b306f633ec6ec81251b9a049c094878d00620c7c811825686f7057c067801f06f5152e3d9853d1bca12ec16c806b024a3734049878d22ba456c3c491170a82377c323845d9eae00a2047c08f1bcd0b660928dcd03ba22b20afc1251b9a152c6ef815f03ba42320afc02b004a01e422e80e502be373c9be82d91bd255c46eb84af01ce45dc6e981251b9a024c2a690f482bf0b646f491ed02bd153616c8de922ee556c6e9415f824a37340e891771ba60b646f4955b22ee374c3c6802b004a01e422e80e501ce152c6ef815f1bc204a40938c5b264e375433a8db48a970b646f4802b004a01e422e80e501ce45dc6e981251b9a024c3c68647097215346e781d125be3d720afc2d91bd200ac012807908ba039407391771ba601ac0928dcd01261e3425a815f0e7a152c6ef86470a9a373c0e8878910be1a4a2a6c0e7009a4df4a9b8d5b19f5152e0af873d05b237a425a802b004a01e422e80e501ce45dc6e9806b024a373404981270f1a430c6f281dd0fc1057e16c8de9096a00ac012807908ba0394073815f1bb645dc6e9806b024a373404981270f1a044c2a58ddf02d6430c1cc8de5068a07748948d748a970b646f491771ba6191c3d042d980f2057c6ed81250252049c62d874905b21b9c0b58bfe85b31d2422e8c5b00f20494093812902be376c2a68de10056009407280e71b9a1e34089832d07320d1486a8dd705b21f743ce8d750a9637922a6c66f0ce6153437347a18056009403c845d01ca039c0af8ddb22ee374c0928dcd0f1a044c25887a1115b14f46f247a180d6024c0ee914723fa0c243d08399068a) (q (ReplayFast.packedGroup 6 0x23c6e680291b961e340898025005601e41118de5017e05746f4829f099e03940af8de326fa48140848dcf1bae33ec0bb89b482bf095c0af8dce84af003c6ef825b1ba654dc015802502ba37a41118de528fa375c0268cfb2a8a26820afc0bf02ba37a414f82231bca095c12d8dd3001e377c0148dcb00d21e34089801f03a64af4891915d19f605c48ad841c82bb088c6f280bf04ae023c6e6800f1bbe00a46e5878d0226007c012802b00f205746eb92051bc6057c6e781d3257a33ecaab8107098e44bc6f08171012e448a0afc0bf044637940ae8dd70052372c12d8dd304ae1e340078ddf0c8e093c22e415d801e377c12d8dd30c8e088c6f280bf04ae00a46e5878d004a00ac0af81d31b9e01349668cfb252a378a05fc25b1ba6003c6ef80291b961e3413080bf05b237a4323824f1bb60b041638dd71baa4c4c8a08de30f8a20949cf8ed31bc2421c6ee40bf81c6096c6e982231bca003c6ef80291b96044c05c823f0f66378c6eb833705860af40ae8de91baa1e5432380be85b3096c6e980291b961e3408982cf0592376c6ea81df061647e2130c25b1ba6088c6f2808f1b9a00a46e5878d022616146f0809704c20b646f482cf1bb6077c8ed42d9811e37341118de50b0a37842b6825b1ba6003c6ef86472741098607182231bca00a46e58113017208fc3d98de31bae0cdc0ae878f10560b6212dc3671b9e013467d82610c7e00a46e5806904b60afc6eb87b30f1a0b146ea80950596376c0ef915d22b6003cab18dde86cf096c13082c51baa02543c682bf1bae1ecc0148dcb00d20b2c6ed81df22ba452c089801f2246055c0b88cfb0ec2022a16cc08f1b9a003c6ef856d0b0a35a46f0426184b60afc6eb87b30052372c1658ddb03be0b146ea809506f5096e1118de5011e3734096812b0052372c3c681130062316c12b82611bd21e9414f825b0612450c0ef95671bb5098616c800f1bbe00a46e5811300620d9c67d8431234e18fc20a88212166094c18489d704c10d9e0078ddf005200c41298de726c63fc46eb432b8bce136216cc2231bca095c0148dcb004a00ac03c8de3259a13046e780e503a6042467d8177044637940478dcd001e377c0148dcb0f1a044c891881f012e10b46f08ddd0b0a421a12bc025005601e4073823f01ca13046f142238062088c6e98257059655f41118dd304ae0b2c0148dcb03c2003c6ef808f1b9a04b4095878d022600c462d89590f2e209416c9143012a025c0088dd51bc2105c31f825b0cea0cac37342d980620b6212bc2231ba600c412b83670f66375c15f82d985b218fc12a43679bb60d9c0078ddf022600a46e5825712b21e5c412914b0446374c0f0808f1b9a04ac034878d0062450caa780111baa105c162863f265e096a1b3c00f1bbe044c0148dcb04ae25643cb88252296088c6e981e100d21e341b391432a9e36221b3c08f1b9a04b462d87b31bae0afca5b863f05b1095e1118dd3061200a400785b7011e373409680311a3a095a111c39b1bae003c6ef82231bd2191c1b380291b96044c15e82c11baa376c185874912b10d9e0148dcb06ce1a4c16c42238736375c0148dcb03c21e3408982c304460a7c8a1844d0616373c22ec3a51bb511361cd8dd70586088c0148dcb03c21e3408991232286152ca52441d889a022a1d1c64702bd0e6e3d983678052372c0f0800f1bbe1e340d5d54502bf4b7c9dc8416811f023c1b38de90052372c049800f1bbe1e34012802b00f20b0c111815f01ca555c085810f19f6373c6f18177095644920afc3671bd200a46e581d90126003c6ef80690f1a129c26484c30f1637846f1882502bd023e1b38de90052372c0ec8093001e377c034878d1bae1ecc22e878b104a023c26484c31bc2378c0afc3bf11c2103a047cdd70f6600a46e581d90f1a024c034845d0f1621840478dd3035637641858ddb0612057c1b38de903465194019801f004a00ac03c8c5b0c0a3794335841d0052372c0ec803318b61cf42e285c30ada15c46f0847107460e6c6e7873b0bd2122c6f1466b8052372c62d8079034651941b38de91bae057c0d58309011e374c1858ddb0c0a37943d981d90f1a024c034845d0f1621848ce879d022619ac39e85c50ae23402335c079073219cc1a291548c0b00ac0128033003e00c43a58fa71e260e6222ec0291b96023c6e981ab0616376c1848dd702be0d9c6f481a3001e377c019801f004a00ac03c84b7096237946f0874b0ce610761cc937b119906ae6eb815f011e374c0078ddf0052372c012802b00f206ac6ed841d094e12ac33580e526fa33ec44a8dce883b375c3d9841c8357057c3d9808f1ba600a46e588a9001e377c0148dcb004a00ac03c84a7095603946f1810926fa33ec6948dce82bf1ecc1b38de9011e374c0148dcb03b2003c6ef811300f20b3c1648ddb1baa0c2c1a3815f083a06ac25b84ab0ada37946f186af0bf645d21b3c08f1ba600a46e581d9001e377c3c68647097211743c48dd70f660d9c18586051bb51e2622e800f1bbe023c6e986470052372c15e956f1ba911760078ddf011e374c32380291b9611743d982d90d26375a22ec00f1bbe12e40478dd30c8e00a46e581d9012601a43c687890f16445c412845c8d2737642a5c30b1ed90d9e007854b1bbd0b660078ddf0052372c0898025005601e4073823f01ca) (ReplayFast.packedGroup 6 0x6360038cfb2482001c67d807f008237741e084410849046615c891f000e33ec03c80e3094e013405f8ddf113a132c2628de31bca378421d9051211607740f182151b9a376c6ea835b270e08446e840bf88661d7a026c0070499009e48f800719f601e401382c31bc6039411f843b094e133426484cf1bbe37846f291cf012e208c8ad8825222e1dd405f92d3007e37449d6804d1ba502fe03c891f004e378c0038cfb099237842668ddf239e20943ba8823222e456c04b84cf1bca129c21d823f009a374c3299541000e33ec0078c5b000a010401f8ddd1ba2442410b936706120c9c45c404d800e33ec00780791b0e092c0418ddb061255ac1d28dce800f01e40378de7123e02fc6f4818d009a001c6eb82c30d3e0392003c04d031a18fc08c8ddf017e37a46f3891f00de01e40038de30986423c0728ddd059a0b2421583bb1ba637549329140800f01340c6863f0232377c05f8de91bce247c0378079095610bc00382cd01ca13241308de110760efca93404d831a379c0838dd70212378c08c8ddf085e12ac31f804d1b9610340dd404d9bce041c6eb81091bc604646ef842f0956063431f804d03773f3ca9c404d831a02fc6f481bb1ba619340848de3020e375c073863f0232377c6f3804d1b9e316c2f385e91bca092415482ad1baa376ca508cff08230c8c4c6424983a610bc255806d22de44b44148011082106ee08c8ddf1bce04246f1842f0956041c6eb80e7031a18fc0268dcf05560924226418d8232377c6f3804d1b9e06ec6e98645031a039c08381091bae378c22682ab095610bc124c40d27b2527a0c6c1191bbe379c0dd8dd30c8a02fc6f4891f009a373c0378079000e375c01382c3083a378c0728de1095610bc26783bf1a223792003cdd3023202fc6f48de7123e01bc03c818d01ca130c0038de2831b379c08c8ddf0c8a02fc6f4804d1b9e0b241678dd51bb606348a0422180aa44ba0ddc0bf1bd2379c48f804d1b9e01bc03c82cd1a3e4ecca0993a3237237540108dd103760394897808902e2109c0268dcf017e37a42618de3099e37942f4823f094e137c41e87b5040106ee04a81191bbe01b407381070212375c6f182a904f212ac8894119aaba02fc6f487771bae13346f3891f009a373c037807901ca0a9c16682c9059e374c6ea8ddb042a046431f8249031b45ac3ef8d6a823301346e780bf1bd20b3c6ed81d50592375404a87771bae0b346e9806b054e1ecc08c8de31ad61f7c3ed916b105247d4256830b21b902fe6f380bf0c82377c3218dd30c7e06340678336831b379c05f863f0c82377c3218dd3089202249b08c748233042492840bf817e08846f140bf817e377c6f38ff11bae552c05f8ddf1bce3fc46eb842f047e01346e7844f1bba0e6c69b915b1bca20ec5fe8d3b1bc102fe34380bf097e1aca05fcde7123e01e405f8dd30232375c08391e68233088486240bf9bce247c08c804d1b9e02fc6f281d70376376c22e8dd70f6606346b5445d817e37940dd8ddb0e7e12ec6f3891f023201bc03c810723de37548a087c5101e1a420ddc4bb1bce247c0268dcf00f247fc6eb82c12aad02fe6f3891f023201346e780bf018607544e68dda817f379c05f8dd70f664ec48c8418d80d6379c48f806f001e1f7c3ed916b25ba092476f8de1041e37441e48053006d02fe6f3891f023201bc03c810723de555c6ea82c12282376c3e0880910b606ec1858dd91b96063405f41bba2821f0440487bd1056041c00780790f7e0ddc6e68345037615b42c28de1096a4f2422f444d855612ac21786452a7220ec8ad916b24ed107626482c32aad10360268dcf0bd222b21cdc4ab08524932130c04d1b9e12ac2678de52a9217a4a9c40079bbe374c155806d047e129c9898de90992133c6f08de5012e0efc470912b001e01e40eb81e11b9e372c0268cfb12d6208c41291170eea020c003817104c10dee0eb8dce86cf375c3d98255042e087c6e891611ba90ca60f081e306510cde62d8535296e376218cc07923ce0b66698810b1b9e043c6f182bd9bb20c2418f83191b963b3c6ed429faad23752130c30902dd096e0c8816f0a6e150ca0e4257aa76373a126c22319f502fe007807902de15241848de50e7e294c4559077068a15b405f422381e2373c3d9953c82bf0afc2a6415da25a25aa05fc1bb1b99023e03c80730ee61f8c48f80e523ce0b346eb8de90f6645b2014c1d72735009e087824c804b373c67d8027004a1e12013d1d500f200a41618790804b00940bb80bd0186003c03c807300ea374c6ef88951a5212c401383091bb63784041874b0ee218041cc87b526da37341a293250bce023a014cdcf19f6375c01284a700f203940148dd3017e376c0af8ed725c60c246e78cfb004a030c253807918b617940ae8dcd234a1e54405922b1baa19c44c683151bb1057e67d802502ee44146f3415d98b6057a05fcdcf19f600a46e9802518b61d2c05f815d02bf22fc6f084b11bbe19542a3825482bb01e43a5802526da3734047834527c20e6205fc07925c500a60128079112a34a41848ddb0e960e641a2802926da3734971808f818633fc2b6840d02ad00a603c8c5b25c633fc2be89ae804b0b341678dd31a52376a007cc5b001e377c0478dcd025604b401284b9096e12c42558de91bca37846f1866f0dce1d1c2fd88be804b))) (q (ReplayFast.packedGroup 6 0x373c0bb815483b7003400183090012372c0d5876b227e275a0d5c00719f6009c073854500fd05560aa911b236106360ae800d00060c240048dcb03be009c073800719f606346eb810f0216378c6e7843702ee4ebc03e418d804e039c3b7800704c9057618480091b96077c01380e7000e33ec033882922ba1dac8a581ab02ba06340ed8dd6835700246e5802701ce001c67d8067001e01e46f1937d021e373c6eb91c32aa24b020c6c0091b96077c0038cfb004e039c06580c9001e316c6ec8315064206346e8803f0a8a26620c6c21726cd0576013800719f6042c0ae40bf804e00246e582411bb6039c00780790e2e22a419c8dcd011f0bd40d94009811e00246e940758bd2170a004c87f00ea44b40138009021e378c0038cfb086212acaa2841480eb009c004800719f6316c03a8dd305b21c4c29b87652316553403ac76b004e00240858dcf021e378c073800719f6150429e8ddf1bca10c425581d7010602fc0b882b71bb2127c6ed400990fe00243b58dd7011e374c15595450a7a01d46f24009801e01e40048fab02dd00266eb808f1ba60c2445682ab000e33ec01384b7017e075c6e7937d2a6e04643a9800925421f1205fc02701ce06aa047c00f00f23eaca95816e80eb12dc896802701ce001c67d8067082a105c218801126fa0dec4144027817e377c0138075099606346f24075811e376c013823f017e377c03a80790446372c0ec81e11b9a379404d90a5049237a2047c027017e09346ef40278496378c11f80bf1bbe01d4013808f1ba60aac0038cfb0f6601e41308dd5013a095c6ee8041086e093c4cc8773012e1f8c6f084c501ca0b246c68de884af09846ea809d0496378c11f80bf1bbe01d4013808f1ba60aac0038cfb0f66019c03c83c104ae457404b8de1098a4dbc0728ddb059237a469c808f1ba6556c48e425784c2375404e824b1bc602fc6ef8075004e01e412b82b9084a4dbc0728ddb059234e215cc00719f6019c01387b3011e374c15580bf1bbe13146f084cb1bca4e6c8b742618496378c11f80bf1bbe009c0478dd30556001c67d87b300ce0254993915d0c7e45a41278ddd0782095c72d91111bd1095e0038cfb0496378c8b4824f1bba02fc2208dde849f010421b9540849708fc05f8ddf00ea009c0478dd30556001c67d87b300ce01e425f824b1bce247c07282c91baa0254127915d264e45a431f92c521223772127c24b017e377c03a84bf00f2379c48f80e5059e093a125cde7049637846f480bf1bbe12fc11f8027011e374c155800719f61ecc03380791e6a1d54127cddb049b077c0f190dc849702fc6ef87c70c7e023c05f8ddf004e37a41258ddb047e374c15587b3049e3b8a125c0bf1bbe12fc11f807904933cd46f3423f817e377c03a8079276237a411f8de5095a12cc6f18de1088a453c350934c847f02fc0ad422390fe02fe05f80c3044502fe0038cfb004e1ecc0478dd30556551405f8de6844708fc0388249096212dc6f082231bc90926013808f1ba60aac3d981aa8447088c6f184c1000e33ec03c914f0492109c2169555208613fa124c027011e374c155800719f61ecc6ad8de91bce0b243228dd522821f1489888250ed6104c0048932847f088c6f18027011e374c155800719f61ecc6e58dd9047e18fc1248de91bce10cc05f84b71bca00947bd830b29861f0489890b30ed6275c00289328493009c0478dd305561ecc124423f804e023c6e982ab0f6608fc6f4824989720e8a11fcdcb0446378c013808f1ba60aac0038cfb1bce130c3228433123a26848ab91391bc2379401285ff0ce637548a091310ed64b146ee844b091213fa111c027011e374c155800719f61ecc21884ab2a8a1d7a0ddc06724cd023e0dd82c51baa009c3d9808f22c23742047c02703760b346f48de7000e33ec03987b3001e085c04789b71bba4b143b987e322d9023e10b8027000e33ec0dd82c5059a038c06a8073001e023c9628ddd00c200dc1e3867e837701cc03c81bb1bc6453c6f0823f0446377a11fc1bb1bc601cc03c84bf047d088e0dd8de300e601e41118de5098208fe8ea80e4844706ec6f180731bce009c0038cfb00f2247c07284c31bd219041579157031b06346ec41bb80e6009c16880791bce247c07283671bce009c26882d10376377c32a86b88377009c7f886a91bd1009e6eb80271bcd063688a81e11b95057615e8dce823310c4aa0404daad6373a013c00719f6247c013863f0232374c18c93ad009a374401f818d1bbe19042198de900fe13243b5815d1bc1063615f83368233009c48f80790c8619146f48ddf058648fa013c0271236376401383a1000e33ec0398dd300e2088c6e5800f00f2376ca2d81df0d1255ac12b4027804e37a448f800700f206340dd8dd30cc204648f780e51baa093416080952282376c8b585392762361c6f241bb831a009c48f800719f601e48f384a70846377c8e8823f1bc612f426094511bc2379412491091ba2088c0dd4249800e33ec04b84330652088c3ad423f800e33ec219891f001e316c11f81bb1ba2442410b871526ce37741cd8041104a1dd4aa0418d923e001c67d818d1ba60c6415f93ad1ba201340dd83371bbd08463b282548377001c67d8433007e129c967418d804e37a40038cfb00f20ae408c91ef1baa09348a091310ed606346ef84b9017d) (q (ReplayFast.packedGroup 6 0x8f6030823c8f7f1004203805b21451b460a283d313522244368888e8f7b0bd409592ac8f6746ac0b747a58bbe2072356c0e50bba1ab440e47a38f4603942ef8e0e8f47177494442898146169c83e82888f43049c17f479d8d0a544a1f8c3f10c6d1e56a7a86ba8f27181c8e9479180be54a23c6d2d919f91e2617683048f0b12bc76647778a5e051a3b7c52d028d0b2e1998335059608423b0cf871df605dc6b9475f8dda4c3a3adc5bb21c51d561be82f526451d4e1b88b208e931cac179888a8e8f16b44b9473d8bb21abe288931a89b712ac26d46918dde222439988730fde1a42349c683045a21bc3f38691aa1218b2344c0c50dc24e4233fc6f91e2919ae737930c8cc308dc8d1823a8caf41a433e4653889e1002326c59f2595186619d90fa8c0b12ac95e45ff8872189c33645c58dc60be417b93c68b870bb43e9454d8a1611aca7185308a97042c4ce44d389a616f492a4549a8f6178c97f454787e218f22a2c1b3037207c42c4449f9b6211dc6d7445d82663c5a20ec41d08ba2b1a22fc0a104f6097a22ed3ab083a0f5c55c444d80be49e220ec9bf27550b4e70d8e331c0e391470882d31c55105e20b8137027a28b220bca55026a2dda209c0ff016910362d28e00868f1a5c69942d381ee0d1c16943c7897a11c21d1c4b326f10e6e1b5826f217a3ee21bdc36d29a90d9e08f81e503690cde07f832980ae02c2142c68305090c9e2dd91c086431a143408b34854719f415184c91c510c6601a82750592219a18ac46b25090c2e30f80c485b3362c806843720110b160cb8a468117014c04542c384de0dac15142c1a9a61cea15ec2ed22c50ae697a8061250d0a7ea638ff7212a3cfa132c16105ea3c6a130c69b24f9095e1fd875684a71b14840424f8c32108432c424da04240041a38f6a8497169409b930e849300cc3e14247826e04d45b8423f813e131c9c44025804a38d470e82791c59088e7868eb502ea367a10fc3690761076e0f294dc8357504c33c418d85c60eba0afc61d279d0576175947e82b7169409e8f650a49055634288c482231a1405185a7208d03663438948819709bc33e40c588d619f205fc6e30db60cc203cc4ad03c620a2026c2cf271900e608f81b4804f01449494025804a3fec13e8fba804b0a0413d8fb4801f03e4948400d842e4eb411b93d51201002602d9444800f123405a4005801e0c240268dd30012372c0028027000e44246e88d832ae9001e0078309009a374c0038cfb000a375c15782a9001a37a46ea8ddf1bce41aca9986531e7e3782007c0091b96001c67d80251b9e05dc002802701ce003c01c8dd705520ab40068dd51bb6377c6f3843301064e543b592331b9900e60268dd3000a00246e5802700f2376c01c8dd51b06374410b815e807301e46ed804d1ba600246e5800719f600946e78177004e039c007821f272a37348fb8039007e3744145823480f3009c0878de3009a374c0048dcb000e33ec0128dcf02ee001406280c101ce0aec6bd8de900f61dac4468e66809b376400282b71bb60aac89a4025800a009c0858dd7055a376c1548dd5055e37a41558dd3018a001c67d80252aca1daa012c0270216375c0068ddf000a0ab46ed82ab1ba6550c89b400d800a0ab46ed82a91baa0abc6f482ab1ba64f8483c4005804e003403c8ddf000a032c9be4005801a001c0aa8027022200946f08dcf00f2377c0048dcb19f6056c6e980050ed644fc89884fb269a18fcaac8156804b00246e58007096a12cc01240059b9e056c6e980091b96001c67d817702aa009c08880bf001a01e46ef80e700f601340028ddd212218fc06c949282b702fc01380cf29f200246e5800719f605dc0aa8dd7004e039c8d8829f0ee61f8c0aa8dd7017e003403c8ddf004e039c83c916d1bd105560068027021e05546f140bf801a0c2405f8dd302aa00246e58027000e33ec6f1937d021e373c44a8dd6817f0c2406180091b96009c073800719f602fc6e8815526fa373c0bb8ef12361055603c8ddf019712b469340bf804e033c03c8ddf042e195c12a40798012372c0138007095612e425b8de326fa00966f480251bc9003600680091b96001c67d815b004e05540048dcb03b2373400680bf1ba6032c03c8dd701ce001c67d800f272a3754ab4913682ab003405f8dd3019600246e5802701ce001c67d8067221e001401f91451ba20c240aa40cb801e025404980ca817f00340038cfb0012372c05f815b9bb205dc88e40cb9b9a4e546ea40bf804e039c05f8dd70ede009c073800719f601ec0ad80030195056e01380091b96074c6e7937d03c23794073800719f6020ca9b815a819702fc6eb80091b96001c9f58cfa817f21ec00640798012372c013810b1b9e074c073800719f6019c9f3400d804e039c0038cfb00ce00246e58ddb03be02fc8ae916b229600346e9830b0196004c4eb400d801a001c67d8079007e37440aac217004e033c1294079801a00246e58ddb03be001c67d8067004e039c05f88290ed6003c03c910f2ad6373c0d5937c809b001c67d80410099032e1858246809b009c073800719f6003c03c824f00f64df402640bf801a00246e58ddb017e374c18588fe817f560c006c0091b96376c0ef802701ce032c0038cfb001e0c2405f8dd302ba025404b800d1baa378410f818d1bba26dc6e881db26fa) (ReplayFast.packedGroup 6 0x143a7bbc69704de24343a649138c3a3e423d2c3df14791ab600d86971e8211ac18a89131eee1e9413491eb21c21ab27bbc69708d60c547f689650db60b1c97449138036038c06880e11225259e38789669ee34aa42c64f65a2f21b049684e4b8bb225a240fc81f1c953d5e00d89ef05c61a5c7ab86b7217613d4272848b28f63d9433b4f5780363d0434b86d30daa0b8c974874d1286398c35b81f7058e471a3a4c4552991188e3a4862300c93afe16389651eae3afa486d285121a250a7aec6971f2a3d743594f6d80363d042f0854905ce3e527b5c6631575207600d86970d663e547a0881d0cee4a047b2c6db25d13d7600d87111c1a4a043a64f5b824e45ca7abc6dd079a160c9444f3f86da0eda79dd053209e15c47b84f358b5626ba76fc01b0c2211ac33e82731dbe11741fe92869dbf006c23586110cfa09cc9c88f2b1dbe0d541fe83ed2a353b7e00d9391035e4c6c23585ad2992434427a8edf04c209c433d4f2b80364e440d8931b08d60d6c32b867b214a13d40548d849e4b09bc95f80ca85cb1c9c1728abe93930ffc4e48530981b02dc45e80590c792fbe5fd8bef18193c8e3738f1f803641a20e3c137038d24862e5874c922711b4356490d8c3a3fd2172c70f25da0b92482c5ad135d036612e80d885834dd43698369202606c40d782c091ef17646f542e585ca1cac3948d1d1789231e1ad81b6893f127c685401b8036156c463401b918e157c00d88c691a70eec1f048c7918e158448248c7920a248447b88c70aa6243409c855911a6244a6ffc1391bfd310e0bb817318853c6e2d4873a9de316ac99d4d8d86de3632776c4ab081d166639485989b130bac6c44ee585d61ca485640b9817201f2445c68111153b8e27b86b69b8b3fb4370931a9b7f1b9c1ae94b29a032af4577866515e5037666f8dc501ba417a66fccdf1a0236fa76fc4e509ea30124acc95906061b243678f3a9daf185410b8638872f0e5c2f145498a9251ec9594ed388ee221a767c36d05493b36a858a849d274a7c4d24dbd835236f273cc09b1cf1390672081c31f3139c639b83b69cdf1314a6d4e67814600125cec2791c2d07d6671840680232e7400881f48b07160c26383cc9cbb0dac1af4e458a1e14c271ad3cf28d5145e28b8f1f09663c8a28bc4b709623caa22ec5190a2e00da099c13308ba37c423f8f289c6712bc26f4e2ba766504c4a4823a9c5339040e18eb89c3b032c26492f89c37016411d4e1189fa1ada5f3c7270e562f9a3bbc1990eed085610a82b104c5383e220934c9c0f187c13686789c030dac6f4c26f0541355604e8d549843024c8fd435983de0d645fc4c1397da304c1ed8c209bcf03cc90792c49bcb1bd492c4de386d20d7a6f0d34d0cf5377e9f98a8c9bbb1b6c33c4ddb8b4a40da6ecce9300090c76a0b831c9baf07cc0f383b09bab185c6dc407b807a03c40bc807a9ba70254154915c9ba302540488e2a96ef2ddc8f8896a9b9f16c42788dcd8d76128408083509ad335a495788d69b9709bc4a44dc38dbe1b8c32d435189420d4424e4b3b9b86308c3428b3a9b871a0c3408b289b6b1a0c6d8c68114d136be115917e9b57132470a4d8d8dfe16ec875484b909623ca440c7290e562d52096c1b9036e3d44096803301c210942a7434b8ff6213c1a586cf1101362e0f881b69b131bf49f74d83a76e46026bfc695220535f62a981469af704149004d75a82e00dc30f89a68d431324238425184a21a844384d699ad218da52cc29314b204d45bd4d5b9ab60c1a6b8c6ab258535a698382330c7928a60d48a289acb0944a034a29a79a460206ac0d5282e28a25cccb3f027a2e626adcb5b027a2f72514c717226636aa0c1c0e90305091e1238a51027a28a26a9c59b038e1eac3d390d70fea370a6a4c84511e528be5178137026a2de2125c1350b4a092c36790ac9a873a3c7c48eec9a731b8c1654d379e7e3fda699d225094934c668f8b8e9a533fe45694d2790ba2f62159c2b705663f5a4b3c9670a7a4ad49814d1f9ff230da68ec6972a2915161b88f5a828315142c7413f827e050401b481f8d02207a405c10d101534460e991a48ae7165c2b94d01885e352267dc4672a39316e1b594cc97fb0254a6c4be581e6020a32fc4af27f1115e32f84569707169497e4b7789624ada466c44511992b7e23a953494ab10eca9f481b8956206a127c713049d291e14890ee804f065c0134a2d8b664ff2515c5a92a311c3630b870c93b703a4a5849d785c648824bfc03b298101ce039897e939b0cec72e49bf8b564c12162c4510589178638785e093430244a54499d820654022b7c72b0add01be037948e92e70674a0846c38dde1b0a4acc6ed202124ce2d2901688171694205491b86da51d234ec6831a85197e32f869c92230db4a2043818e2e0e02477c597273923863348f9687970f041e58530919b12fc3c9433f867e3b52462c6770cfa13346a948b981fe4b52456c6e90dde2e0a058c0ff016122a602e90f082bf12444d2407180e2027410c811d00ba00dc86981f306ae057c9234895885635f2446d127205d222e2cf83df267d21fe75190e290f71ba4a89486785ce53c242fc5bb26a1208e17186612881207e2d1921e84971bb4125480b898601323f0d28d009a478a3efc4c923c51f4e0d189e28f8b16c48a4418d86da06323e1c13d2939)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c14190a683f307e4149c2650aa623820fcc9650d2e07e2141caf50e4e16720fcc26505062d7c7d08f6b11c22594343891f21a60a4c4de8af1247a1c9c98682d505ce0eb4448888f0b6e1f9c8388e43207a168413087a902da37040fc844121a2068c59a8a832752072a141cb5f123e1aec1738549050516763318ae715ea424c56a8a891556282c2ce81390d550a0e13289651f4208dc7b586870dd2051c86989bd15e20a4c6378eb51d2a31c498682d51d9a22442db85a10b7617a43d4886b1c26073494c82830b5a2cd25afc2651ed6238448f84d109da13ec2a48293138207ec60790d315e21be4986889910d217cc5c38b5f1861434e3318ad51ff22a22149c293165b36d45638685160b2c147fc8b2c9ed715847b550a7a0e62bc2849c6630d0629ca7b5c26511c125964b28265123e238468786b292cb25943594af58cc62bd2721cecd15ce2e1c8bf8be092cb099447084e7123e429c132949901be259438b816d06721b9436c86e3296619e2149cc0f052636cc39586bd0d92283ca3f8b5a8527303c6d9829292cb09549d9861f0cf123864708f6b11c22ae2457c9650cf50996457909306761c541328e42a18b13fc8e9810f0769430e48f904f9f161aea457c8af209e42962a88146a09f22bc0a3909325e6413a32cc69f08461962457c719115e42946ee84ed09e215aa6e0c94d02da3bfc6e050a58e2a37748499049138a430c27e84e9214a301a861d093209f377438a904f27a6390e48f8e430d2a429e7c586b4a09f2714824837d05ea1c5427384fb214a0ce40b6904ea14b01cc0d7829ea1271c547fb8695180e52646ae504f89ce247c5fb8f8b29dd253628885db28050a4e56c8aeb0526253281fd2c9150534de06680d10bc922be38c8553115e34dc76084f11bb9378608194349a6f22bc778903e915f37744578bc78912531a411c36d104522be6ee855329be2f1c38a94a71bc2154426085b7123e4f4c2f291d31f16142c2d58539115e34dc1b7858f26560eca6f0c5510aa6529c6ee93d31bc240fe38a829e9ea71a54a4c4de18dea16ac81f88ec9bbb1a543594d0f870e0e145fb4c018dea142c3734bf789ce13ec07243918b121cd4373438f871e0e440724bf5853a386c1504bc989d203925e3cabf0cd22bc22a5d1e10a961f125e2c6e10c9e153a5e1c4fd0d752e5637c85950b76433a5afca5d1bfe2f825a7c2f506fa3d4c8244b258e5625ea144c685051128a62cd8a28843f0df410f4b1b8e4e43f24b3c11d0669186e1c380e48a27144c30d48b385d64daa3e7c37f209d0d2e1b894770b7606a41a588b28f13085455e46ab8dd2510c3ae8fc721ae189c3c4421595222d7410a930d1122223c3fd86ab06e252bc7bb81a9164a3002355d30d113221a4447907111220b945e486ab178e343c4bd8b1b06f62f143b3d47726820dbc0fd89c08d571aac1bd8b948d5716bc98688910dea0b944b3897b21762c6a10acb5d15221bf49868891111e1fec3f88b4f06e20bcc6ca90730ece0c342db8885299e053c0d286ab0f9e0854430c5a50b422fd210ac1e105ca25ec10a87cb2296459c0b8856a8f9f1feca67825d110a1a1c60085111fee37746f0854e8d574c3444887fb299e22140d481a305e6223c3f886fd06e20c346ca907309761d9c0f085b70bce2d7c35585a926051aae17286ab12f608542e088610f9d2d7e3f38bf710ba2d7a5a7ca9116ba4c3444887e7178621745a7503591de4d040de88f2a04f16cc85d4b5d9eda2afa311c5030c452c961b8930d11221fec5ae866b22e249bc1158b25204b09744eb4f7786e241c43fc87450b6e52bc0d188ec97e7528443846ab8b4a166c5f946a98d521aac0724e438d52390c26292c29d8b4ba41c5838d0d2e1bd42d98ebf073a3b12486c697121a4ba275fc2e721c138f63878f768da3183437d86e90da130060d48c00921b3afc4864d0f8b422f1a097c12f04ae00da4b3c59b178917662ec8966935b409c4d6847708ea38e24d6d02508fe38f224fc49f135a11d423f8d0ea04f38fc81a8479204d42361c48019208d2e565ca8b1b22e22d3a845c38325f513ce17384f2a10327048498fa08a9317842a444f39f16408c27942c18b960b02722c1010169006e00d8e449aab006c6aa4e79803639e222ec01b08b938d600d8e349aeb006c6ba48a9803622a209fc01b027d35a600d8d68863b006c18e40d580360352462c01b11891f8600d87e09017006c40547a380361e8a3cac01b0f29195e00d86568b8b006c2e2423f803608fa30dc01b0c3541f600d918684c3006c13045498036152283cc01b229d002600d8008936f006c4db404d80360132762c01b1d8941de00d9430a0d7006ca8d506980364c1a602c01b18093c4e00d8f12a0bf006ca7b5053803652b2828c01b2989413e00d9396a08f006ca3d50438036520a81bc01b290d267e00d899ea047006c97f5021803651f24f8c01b13e1405e00d9444a027006ca29437f80360dfa808c01b21e525ce00d897289c7006c271500d8036505a270c01b09c1402600d93fea003006c9bd4ffb80364e3a46bc01b11ad254e00d89529fe3006c8f74fcf80364e2a7ddc01b26dd35be00d8d6e9f6b006c8f54fab80364b6a7d3c01b25c53e5e00d90a49f23006c9024f8b803643527bdc01b214d039600d80e4806f006c01b450f8036) (ReplayFast.packedGroup 6 0x104620893c0a187430c6b950d38b5e42ea71fd56d133203a471f46418c82190c32290328c833f7c3208fe89fe71acc7f98676a1873f7c2188fe2a073017c20350238416408a208c9ef08213fce245945c9dcf10b47f94da1886e38fa6cfc0cf01be0832600c03d0076001206ecc0101b936666cf843b086a36626cfcda1086e40a25fccbf9207122364468ee727a2367a853c109011940e66d09039086240c2773cee708523662849c0e322c942368348e94a103166c6174eff8b4e3bfa83ec59b170941ae2d2859b16e1417e2d28b7aa0a716942cd8c2aa0771a04a214623908a188a291c6cb0a453c960278d7285b71f8c16d4e338b4236a2680c42d1b410cce2d48332978b1b6c5e242158e320852470c38321191af64708d0081f703ec71942538d7a094a03ac4ad00e918160788604918f07bc4634cfb86d63c92516c5ad19f5035e06880d687db184c1f6450d8a1a28b23b7c1930edd0a8e1518678a023019c88749f1aa4627c20aac5a702a90c9e2ca832697ff0b3c5ff4785855e1e127a1c36f1e85094e396825282bb1bf40ae445f85a2117a2a6c5ad0a993df607b9552801f075c007407583ae01d27bdd53120d53dae37791a08fd31cac3f440d781ae417a7aec1e51f5528de09a8a369dff166c5b34eb587b60f645264297852e4d6a715c1311de1384e2d285a716c938360d78e030b1a1b941b04e03835e163a6f0c4410a9d178e2f19023256516762d2859c9b831bf48cd4aab9552198c5554dbb8b42169c5d14c178b4a169c60b4dad8b4e16845624333840a0cca3e7c3690f9d09462d282509aef16942d08ad09a1f169409e91b298270f5c6094c7181fe0a82625d4351863040c1504c01aa5e35dc6d684351b752fe6a148d9f086640ba5b9cde10d752b56081903a919f14242d585890b1e30042ed8bf8913f4f4c1cc48038b4a200a22eca9f1f5a2a320d6c45d035a4b5a3fbceb505391a9637e82eb0272380a34fc2eb29c919664ef8bbc8b8b0ebc1d882031f15149e37986350a4d07e69d981f8894302ac250454b8b4a16845b9400d919e003220dc33b287d0e561ca86a51c190f161fc863687031c9c14442cb82723c52128c5a7158107e612a82bf053903563719322801b07e4128891f001a114c6b4400d859607e406a825109ee219c996800d0836464c48f80e5040a4bd4a0f910108e216a4199400da4861c54671800d0fed0cce2e6860884a303542a880d5066641041288ad503f21bcc1b68b5f1c564202128c1f9078a183c7ae838104a21aea1c0c1f912020f04625869f123e0e047da433383f20354379833302ca05b42a585c5006a19622e2c1f90de60354199816502da17142a5c53d0a951966011823528c117163088f5c866707e406a85c515aa227c97a80610cb21aec38b86f3046a44049eb941f080642ac199848f0a660eb4304489f8e2e18dc31e8c311c56370232cc4f109d20f142fd9331084a424498c45c59bba094630782510e2e196448f84f109fa0f147ae80e508420e02229c6f30c22503a1fbc1f70bc906ae9d981aa81ab0fdc0fc80d50b8a227c20dc4e708361c5c7d092d92202384c29b8452913f07e444f84e701c2034448f841b1ef63bfa46bc25528264c52229c6f3123e42ac03788d708a5227e48f863d28b2235a2e2c71707ee07e406a891f0b8a4bd444f8fa11ad24abc6388d0f02d60ce244fc1f901aa0fdc97a88670e2e247c8808e1302da3e2c44f80e49c27247c2e28e130666343c76bc3a10d75058619d838702c20cba1fbc1f901aa3d4c48083f719c61c5411a8ed70fed3d7631b927b0c71149e29386e69d6b40ec1504e95a01a269a721c6110dcd2cd67c583b285974bd40fc40d583f22cd406a8ad50e32247c2b594630e2e0b2c97a8e2b1c2605ac72180611ae9384e48f8dc10c6e01848068e13067137063718dc09c570dbc1d0918320e50b2e38b81f928c6247c5af82cb02d614f42a08e2b1c86018431a90109c874a1c0fc42cb86664f5c1654b3581aa07e419d8b5f166930c63718c309c57247c31e863907fe41a2165c6f30c7a18e429386e30db60b2a59ac33b166a30463718c109c273b5c7154dc18c2a0ce4638d413275a1ad2618c6db06650fb61f6863698234f5c31c4b5fa782247c208d4991f42202c0c64333866a10441994b35a87e3b5c87d4af589ea13940724ad5a8aa2afa208ced72879035638c80d503f108a67d0836d092a4ce206ac90119c6018430786f3123e0354114856b28c6142483b42298aae338c19d8715123e2404030907d0c1e19643798403078a108499982290d763e840064229a7a6431420885e481ab1c5430786591202338c03083f907da15ac48f900d0676059499180d5070e039427a90c2803708a400d48cf923e3d72401c13d0ebd1aae341880287231a044674283923e3ed435d4265a7664e8c14e41f984ca0a0c56a86ab03f22714824836906fa099447082c912ca19c417a90c3099e13242668eff0e2e06d4288839092cb130c35884fb1cf20eca355c6b3123e07e41b4837d138a09949d988e109ce259427d86ab0e322b548298f7c95ab09940fc837d138a4ecc17a904903da46da4b2c3af07620cbc16f95708d570bd41be92f68b3b169c60841f983f20994141429395ea2bc2141c55911c107e648f81f904ca23846878fa107120dbc7b589650d0e)) (q (ReplayFast.packedGroup 6 0x105c97a871913ae244412e85c915860d0c555859d04a20dec526868114710946128888a8b3b16741bd918511221fec3f38a3b23024b9c09a9196947728ec5f0911b17bd2aae1338aaa95874f040c690b901fe254a555c37d2092270485c8f5c8b9302c42e48a4d9b5a510a2e4c5c91556105c4eb825d0162461444887fb028a1a04445837b14732a8c7c68ac29117461444887e70df22b04a45888a8b932aac8c288910ff64bd40a2841713ae0974208833b0aae3fe45ec94cf176102c68c288910fce051420b89d71222157405885c914ee1be451c8ac11bfe2a8a51cca39291629322e4c5c9082e29dc128c68104a2510a2e4c417028a275c488855d01624bd453b859d8b3a26f47b18a3b243a2f62058c2e30e32099c5a8834306fa41244e080b103ca082c7d5801f25763ab40da93010b921b5c2c44b51a78206341028fab06de13a4683888296933d4c1494145828a2a325a0c72b1c65087e19d821e9557105c544c2e30f3d27b65558ac915361a04a75481f819e39dc1d94145903e105c0a2866310ff526434a8a88828b105c0a2881e8fa740f48748b94828b27b40a2929d06f61f4c81d8b6916ce10442dd833b10fe28924f6c7d3028a4a748c288910f5240ec5b28b6912220284208833b13da28923e9c145253a461444887fb05c6275c3cf825d20762d020a2ca7712220284171836d028a453c709918511221ea437c903b16ca289409b8ec703961f4c5b341459c26275c12e82e3230a22443fd92f50f3e05145a0cb41299e2d420a2d18511221ba43408b531cbe0f7c10a814509ee418c5a492eb16ae24a6343892896df0b8c9214a778dea434a4f6c13703fe073240fd2f5150d105e20b8b6f103e27b400694e114ed27b6546881f96de105c40f800d26be29a434089ec903f105c5b78a61103e00348c28c1d1121207e2a8841725ea003440f4b6fa5ea2bc497a8417177e00348c288910e4e1ba46da855116dd2efe00692f5177d105e20b8bf38c2e2fca60ec727253a25ea5dfcac715a6168c6d8481f84a236c220bd2f50e32105c40f82930d7a15945388dad1b6a1c9c374886b1122440c539c66315124d0c54d4a7194e2198c539481fa5ea207c5df8a7715e253845464bbf9b5a36c25b7cc1d10d52b9e0518b6e903f154420bd2f5082e207a3dbc7b71161207e607881f052621ee6da8db2903f2efc38d889115ce45546da887b0e4e207c5784d0392de2e3a5ffc6bb1f16026c00c952317fe53f2315c3691f160dfc1d744178e324bd420b862a8b1b026c04f858c965b391468186ba8c5715741a185590d7a10748144417a5ea10042ac91570e320d0c5df92f5181e2cb497a88d1280a0f4c38d889110de211475c89bd082e449c3154b2d85262cb46d95157a5ea1584200515595823fe453f48bb8d0e22ea6d5ce310c7a114c1f74c2f8c2219f46d5894897bb2f745bd8f8d185d14962928065048d34e63708d38a11b271482493b322a90fbe1ff83ef21191d5619d8754a2ab3d441974513874a501a210c513006e1b94210854ea29f0cec3b44dbd9b7a2b8a18ec31d138145263799012a28f0df48248f51236d3726179834e92df04f44b78dc90e35451609e93f710b92d4e7578b52a2731a5c4a451378f3a29fa89ac36d2671408e1029022a267082c130512b8e562aba894c36f24dd0a8e1b5826f054528ce51981828587545c02d82c2a24f1cc4892851f0d9e343c53f868514c144965358685158144762618350890b169c242481f903e2b62587c6810d062c3a88dc5bb10fd36d66da911a9b631be439391850e3a224488d897b1b61418e34a9062a23729c43428ac6867f078419f51179c220392012c09d123e02640124d339cda34ca012c02511e934ce39c92291a6544560c8854ea2274d3472d867aa2232b2c0518a74a21f1194072429780b20a5a445caa5154e222c551510584ba115493842c7819e0b7416387f70542126435b5103a0da2a6287ed2fb0d2e0e2c1c690f597ee4baa878c59b0b4a2b3a7aac1a91ea92b9e5728ac515a22b9c40f50ef821e13fa851c38d0365308e27190a297df308c5f74ebd8dd648da69fcb2f014630524c3c987297600124a1d1991d79243640e890d1a7e1b6c4a15081a51645cc3a84119807e0462748cdd91d213f1e30593089d07098433c4da5806e11bc32b46498c1a1922609cc1321c1350e2d29080965716942cd8b2a9a7f1a5c7ca86b3289600d41e3490d8d2e24343a64d2f8d2a185c9df4c1b8642306a61ac6eb1d05127e2db86871b8904ce6d2849f02ea04ca619d34d24a619da609c031028129166a18d3f1a5d28fe9a690ef006a30d23d2ca3f0f4a2912444cc231866199c609408780aa021a28ec8891f8e45e4439851c8633187418c90d4986b18748704c338cce19a46194c23a1e2308c61a4c2d8b4a166c61650f38b261cea611c3d707b6308a878c3d907b6305260cc59b0b4230627d9c6eb1f6543be2128e5b269a038c45750e1a84619da86ec0330b5611bc0a050d588d219f22ebc46d0bad2fa62dd8be89d8707dc1cc4e77819a0e62520ca41149616ec5214e69814650b26a1cd4302f205dc73449d993b2481c2168987000a43540df8e768a273c3c28980369b4f4d3472d931e9b4b36946d38ec2a1ab3a142168e869f1300cc2034d3f9f1234fa5f9c69517e63fda30ac6150c75) (q (ReplayFast.packedGroup 6 0x822279c0190cd2188410a825108d616b42768dcc8667094400c86690c4216c419986f5135e159410a4333803219a43108aab04a20064393932904a213c4104c6211bba29c48788a728033082437a8019204e0942104c019066609447ab8208850b16b47d889d0841309444f782e3041209bc70087fd0f9202b43e7869909ca4baa104c251050a0db44f784e7041230a444286fd1852082438d889112de1fec3f3940917ba08ac81244e78b5a11ac87286d70daa162496b8fed03e21a6c1308af509410cce1998018882f0e0c20b433386da094410489ef05c63d5c82f8da3169a2dec38d8891108a0ccc5ad826f13a238043fe87c9170a02b403287cf16c61a6427386b686671fec3758eaf05e6188c5c290e50dae1b549c880c5034609741a742859eae27bc1b685b109e21cec97586d90daa198c34d887f13823b0c3e24019866613cc2a5825125e600642d985cf0d5a1a8c34b86dd0db61bdc75f86770cf2119412e9047235a16dc142885d0d66134424487570262433c6c18b1e850b0a141688f948b9f08242ea93f32a1d152e2a8833289e7094419984f30a961c3c351454b84122e2c6d18b0b13da1684341871c89e7094497980190412173c2798b0b0d0627b4979871d20fa240c2a6869507a64d145c843338412174c199854b0412422ca7086aa8a97152c845872111222974585872d12f50cce2e9888104a224f410484f30666350c497896f166124be128893d09e608243498891110a1bf438d488592de2ed2440c5d304a224f410485cf09e62c2c3418333170a2dec82f871b1122211449788f316c615a452c433386d241ec36b893d09e2240c1998a2b1e56198c59a45d38ba60064104825129c22204355cff916611756a708b188ba708242e9801904a2152c2ea86fd0d56220634b8ebf0a911aae5ad86ab1615175657c8b3f168a1a0c5a045d38aba094499485d489e713c42e993bb040a0e9427945d5910a1754a708a191b12284c90e8b108bab173c440871d0d0628445808ec71605174e3e284f10b621a5c9dd85d50ba63afc16f80e4920713c4199893d0b623afc35b835108c63e2a1f9c0ad07e6240a45dd03d1176237a4e8c46b019633ec3708f2a90ff09bc9778e1d0f920dfa42ec59b0b422cca3cfcb15162240d45894209841209448c288910e4e1bac43f836d1bca27443cf8c2910d51e7e128887f06da27446f282e30412461444887fb0fce1cc45238a892a1e08ac4eb879f04ba533c42e8aa495130b8c8c2888f20e22a244b787d3175d2a267fc8bac948f09441b689d115064614171888f20e21f4c54249d1a1ca1b5c36a88b290ff08248c288910e4e0944375887f10d6274435f85a1263927468c2889110de2df42a5850b11664bcc7e3854c90ff461444887fb0fce094434189d114c6543c485887f027a4bcc53549d18d062982104c25120820944393918511221bac104886b0b36274454192c90d7d27462358dce9353142c459cfed26361a1ca06488593a241aa104c2510d061c64531888525e60822442d18511221fec43f950f14c121fe43f8a64841324f42d88369135e1b6444282090f8a373c8f08361098e3e2a442ca190686051c637487fa99e221412e81a303521a2481f42518c420942032c3db00c9198e1029132871b27bc975818d27821a64105804c84a30e341288663016226a4564425190fe22cc12849a98d2a526411b48b38dfa22cc058425184a221fc1c680b1174636ec4d48ff7298e1a5411b8a4725d63fe44118b9f004622d41e349a984562e9c37d8ff9229a458c4d48b9f161e0ba4176888f06f62e5c8388ba11c7a4bbc6c68baa84a309441c680b10cd2198c11b949916de1a545f6425181622a247fb94c70d2a08dc523836d05c6094497582691046384483c8023040a0f1c4e085a91e3617348be904a951321fc1c680b104561afc058822b2a1e02c41158ba7161e26a453b889115124f9243fca7f071b0e3443f8b570cd2198c2d38681016208ac374823715362d24393905490ff2d5c33180b110fe08da5b4c53100ba48d40a14b578b4e1a04058822b2299173e6e085cf1b452d4e80b80ca96a3115412e867c958704f41838629200d2aae1499063157d2a6e5488d2f15352a3e7a58898951304f45cf4a5da8862a32526cb8714ba243c5dd4a3b89a2341a51cd3a9039927b637a87290e562e1479a8b5a8f4b3ad43d249d1a9c22caa486c4cf17fd222e7188ede903b142c86e41ad803e06b23fec61d21a904be286812e8a8b1c042a2474f81f2425a0d6c0d303591a8e7a08ec4803714c4031801a8bbf081c1da459d94321a0c4de40b181620e3640e8f950d2e0b8c16f82e70d6641e41c6874f235a1b7c3698f910bbe2744486441784de316c6a3425193de526435190231382411c27e8fa0828b0bac1768a8e816302c40a292f5082e2d241288dad25ea2a24331800d0dd25264343869513d9051697a841701622d2497a841701622a24128800d028a2b945548a9906960dec56e4145a5ea34a40a242518162105c97a871916de526434a86bc816316740588c1f04a2051420b82e313ae1e7c12e85c906f62b343408dbd155d17267fc8ad88b3b0514058841714ee305c4b78ad884a302c40a2841725ea0b8c4eb879f04ba2f8c7fc8c3706f630f40d492e70ffa224c39040b18162461444887fb028a) (ReplayFast.packedGroup 6 0xf3c4e286730afe184417a887d06fa17340708471265a122c35b89c50ce60eb43e28ff28b9b184431180da8aff0da499c861105ea21f4824837d24220ec417381e504c218ac33b846d0e2915160ff85bb1aa512066ef8d03186d0fd6103821e858736146118d36854707dc7dd40c58c2209bc31e82a3018a0b0a14bc7e7108a0a5a1c0c8450fce3814197c5a515850b2e11580b0856304d40ff9484852f0c0c367924a843b0da413782e313ae38045fa8d2d0942016410e82fb2192195c70e887f1e990a26006935e84a32d8c8bf8bcc84471b7c372888d062e153a0d0cf5120de4cc206dc09f04a23d8406d847101a2038443040db84a21aec7b0809f0de6088c2c382b101b62404307806120ee442434a887081b70ac414b822b044616042c385cd25f60b4412886f3275a06847d082e7135e4a3c94c80db0f1a1acc95a86870cde0cbc31b88fb0dce27c41e9920d0abe25f451386f7181e0b2c48283810ea60a221c0ca3114220e045124295980201f2144c0051e2a44420d0c2230b021bcc4d782b10456088c2c082d104a21bcc24086b3052a19bc31b83f524a6426c9479299256a14bc0d0897d17f20b9451e8a1714461bbc14444818446160499c42b184a218e433786b28447184431c861104461ce4304930284473d84128809f0c6e01843ca84c90c1253546ee88fb1f1645241118a1f04a23d840308ffb052e073c21393ad270e2684906855f0686365c80f8ffd1fb638dc80e82b1007612b471f4223813e1e542648f8b29aa23ec379873b04a23d842bf90f30c121a1c31b806107a64bec7d08ffb046a42ac2af86f70f1a4e1c14b822b143e48341a18dd70596088c24085451e2a1d4e3358fad173115165178df51ce63d0c753448189022d641b88b4a89034c346d988910d0a21145b291af1449088e1a18a190a8a001411187531b663c542408afe8ea71d4c58b42cb94b22854a178b0b16620b2c2a24a1f8406502a50aca59000a2b9c78a942e910b404c0b7479584a21aca304c5db098e027c7c544f38b52161427986088b9b0944359866f099218dc70a85cd0ab223ea2e6c6b30992464c35d809f0b9a042c3ca8e7911d9173635d809f0d6616a426486090b9a3e2a128c611250e094427b855113350af650689fd057a27e2128d287089609423d0c21b0f41199e9c386b484a34a1c97a8061078612f470a8611013e293c12891491a79094697a84bd250e385430882510de6018404f83c32025094694384bd0de6184497a8e151336142c44288ed14261b7c9e98251006208646f181b284a34bec3798611250e4bd425e8e151336142c44288ed14261c2438983c3216e13fc08491d3136e155c08f812503620d0c4be89ff141e28344fe8a0b13f6199c1b882511105284e37390ab025626da442d28725ea12f470a809f0c222bf45098b1123a6266c29d89c11109284e4928fa68a8b287c5098a110a8a2852588cafd0c22027c4928bf6961f03c40414afd897a4a1c2ed8e1493db27041b689ec95f301b404b84b122b92b5607b913c838f30ec6158a5b03fe071a564ce5b252e1aca555c2e306da0a844eb92eb0cf6123456a4a9b8dde3a822a3c22b0a8e02c245dc891111e213c83888ba81db03b46e94a89895211d483a44db8852136a431d13f225a12dc43188a294e7122c39d4a71803e3e2252ec5a51405293e0679282948f3a2c6b181751dd5259e033806d1b3509261248143201a259a516c3f90c7928ae7ef84b71fc928761b7818c93e3382c31b435fa76650f41af479f8f3e0ec2287c6e11d12143a4f6cc710fed25de2d68f8e8e171c2c9a046a98e2e1aa249ec46b283d24be17c8ee8921b1bcc94c4905943a293c0a38a2f016a399a481d2d9231923be2d6846b028122be9c28e82910b142c37a88b526d12206308898c8357085c0d54875971e04f461b486184c21aca1c8c6eb0721217686c81cc8ffb16845744715a11a1c545a747cf827a2b5a3e4c13d165d1e7e8f483ae8e9b1c547fb8d5d180d1476375851c8e3b1c9c895470f800a37641408ea48d8b28041ef8a028ba7174c4fb46ad8a6e49d2355c13514391aa617c946c8d470344232911d115d19a6124850c8c4b2cdc0ff8a1c8a3b147436286c710ea18c2311ce8304c209c488786768c3b169c60c45d58b3628122e9c22d13f1138611684e08b9f043c5e444e18dd61382251c109094911a613090f4805f0074017840728e10fae2d987fd07d611a414884a28acb1a5c9dd92e90e9a07dc57a454b97e61af2279c10b1cf11066855803687cf11a41f3861d083113863ae89771f65128601a8eb6893f08dc05843f3835223ba199c36d09cd0a4e441849f27b50a1671386471ca1094682286471fd508563758683045a41fa104c60d1ed5006600c8669123e09443108215041106b630b85ad050a0fcc2358a2d1ae24b0c062826d006e06b435484e1094108561718fa1293248f427284f50d3608541bf826f13e108267b680190cd20944310833304124bcc2a982148413006433482510c4208241498abe84131c9c2798019123e09442a582090cd221849868db31122226434186250fce211442788690f3e421457e454b86d216b4482846b0dae1b54706931b1fda249457a890c89e7006433482510c420854279829389da377414944f3803219a431082150e4e13cc104c25109da)))) (q (q (ReplayFast.packedGroup 6 0x21744068f8688b311642b68571118e3d6242ec0d101920f042218037084a42dc325812280e33f5c0c180131fc632c407e80ff1ae63e1c7f38be514aa01ec0b887611f5e3a741488070844f060c0098fe301ce136423b8e23020254e47ec400380263f8c7f284ad044e388c07e80ff10a235cc7c380131fc6060c073887100ce20ec41b9169001e000c03e48518306004c7f180e709bd089e0098fe31fca12b40c180e70122150477d806903c2089a356cd730076004c7f184ad030611dc6ce42279052031c41b856d09b211cc23b86ac8307109c0098fe301a2032465881831fce10ec21a8d731fba041c07e810500aa0f0429c8fd91c463e1c21285410a6a3f942f481d71df601a442882ad055e0aa47ed8fe91fae192c953835720ee089a428c0131fc612b404880e711e2031c23984770ada1ab684a8fe0844f0ab47ed86a72215060e0098fe31fbe06062178fe68027040c0848e231ae6089c0c181811fd204246b9810d1f0e040c71180c91962004c21381c31d3a180435688499fba1ee621c8fe68d5b14bc84883c100be194432581f50a6a2172300cd731fbe08be2198fe6838f19cc7f4410f84f600a63398fd6802704347c388490c02004c7f08029038d004e0878fd90206388c0868f87021235cc0c08fe9044e21240e18e9d0c0211142a08efb0eda1ee43b5913f007603440648cb107924d3485b8535254e459c09089ff002622a42ab85631f5e2acc55e82811ff208ba014c10d1f0e039c0878fd90206388c0848d7303863a743b58067019a00a415682a91fb63f5c0df8f59023e4e4a300cfdf0ed644fc11381811fd204246b980670206388c0878fd90d5a12c45158fe10a7a3bec92291671eb2044c30046ad8ed644b48b480ed1fae12e64b5843f8ce63f82113c1091ae6019c0818e23007602440868f87021e3f6406680c9196205c43b081790fea3a7408e85410a7a3f7c5158fe503ae12e421f876b22d244b47be80ed24fe103c7ed8fd71fba0ee4356822700be00da25cc1091ae604347c3876102e205e474e8541023a441c450443f81ce01fa0c0c1091ae6040c711803b021a039c21f81811fca214445084b900fa138e29e8760897321447ef84b903023f940878fd9055e04246b980670206388c048810d1f0e039c3b584e3105207447ac48518302071e29c8fe48303040c711810d1f0e20340868f8703ae040c7118091021235cc25d80e7021e3f64157843f1fba019c6c791690d0e456c0e388a110fe21440648cb100ba150477d85350a7e26d48558113006e0f247f0818104ee440243fc109021a21c62a08760838f35cc4ed87610a82071c7ef470d837e3d62271c76d0ef21dac21f8fdd021e3f6415781091ae6019c0818e23007602440868f8701ce138c7be88291fb6074c77d812509de11e44ae8fe089df029413d93951fad138e06680cf019212e425a8fdf1fc227a42c284e309de34dc386934c90bb048c4544851812235cc03388290fb63f6456a8fae887f04347c3843f1093075c0e98fe5101f14f477d443f887e3f7c25c810f1fb20abc0848d7300ce040c711803b012204347c380e7019a363c8b4901100f605c43b087f51d3a05ac883480d83863a7221fc43f01a20f0485b90910d0e39f23facf871ae61d840bc92471d391e5663b873a8ea72bd46c2473f872a039238ac22b25e91c3e540813514051c2e0ba8a328e071194905931e8def522c3f287f50ff24b8488292e68ddb142c477468f8dda2562346c2e306da3e84a4c84c306fe040c6f4467583623692315c1ff0e15188e5fb8fa08c13168409a890f03fe21722e6c13503fe4d52291c6110b5a11ac288888b1825122e18290190fda18c44248522890326f400c8a2e87eb1c0c37f8bc0879b16147fa435f83fe3512138c70f1d21090e01094b4843f3bbc0bc8e6a842b003400c41c7a4fe105481586471fb906869438238817f41240d189c504e209cc17a887d2a0a0df41b483470afe08dc05f84550ce606841fa835f05ce3e2c73c81af043e085400680b11bca1f1461482431d9a12048c2889111261ea4428903f038d090e0a3800d046e0f341218e9714b21674a2143cd995a3e1474d873b0386124c70f421583422714138904906d20df405f867306be0b9c73c821f05ea0d1c1fa86752a0a15fc11b827304ba371ca5c82150486269c0a38a2f1d3508561688c9f1f7a328439d85930b023d441d683cd20f6122c10a43cd879a4254998435f8d6e267c1d94243868a0c241af824287eb21f41b48361117e3e2c88b435f857612ec529873f0d1d090e15d8345061232a439d85811ea23be40ef8377101a203c12184b9095e3f347e9848b2129090e15d82f50d1a18fc1af91b6834302fc82480e1098a131c23681a0842b3dfc7e28fc30bd22e2459b8215187d02fe1b489c504e60bd4a63835f2a0a15fc11b904906fa371c1a2830907ea1b5436d8671017e1cec19c833b1ea215b4a6a90e50afa051c05894b9145e3a5c74d8e9914a6090c45543f586d2271417a95050afe08dc138887d20920df46e386770d3217340d794d51f1603941d983f5021a3eac0a38d85016252e45178c6b131917361b489c504e60bd4a63835f228d15fea82941f138a19cca8283cf06d24ce482485810c120bd443e837d0b9a07c42bf460981a23afc238457f86d24ce482485812a0a) (ReplayFast.packedGroup 6 0x3fa47eb8ed3087d03b603780030dca004c7f180ed1eb2162c39c85ad01fe388c0df81c11f0e3a740858fd9024a017402f8faf054a3f74140847f14d1049600180ed1eb203fc71181c11d3a048403788ed029503fe037800301da23b47ac80ff1f0e06f474e81211a9903b60098fe300de3f942568003019a04ac1ac81b31fb60d7417a81e31fae03b471180fd020203fc6b98fd91f0e2ff42f487b5191a05c43fa40ed800604ac06681b306ba3f5c04a83591fb60acc0378fe503c6004c7f180e7024a35cc0828f870bd203b40e182011d3a05c40289262824b004c7f1806f1fca12b40c1803b2ad900a60148fe081db01bc7f280131fc6060c3db40c180061b8c36f86e5019e32c413b827b01d901be0098fe301823f74092806f1ae652543b5912d103603ea092c12500df03ec0608fdd01fa01bc71141258a7a03047ee80131fc614e47ef80d1019a033c3b08fab1c4611fc09240c180263f8c06084ab01f714e47ef40ed9b7e3f5a060c00300263f8c06085390a7a3f7c77d80fb025e35cc6c890b301d904be07d8fdf0006060c00980e7019e041c0828fd91f0e074c00882a91fae08941ab8fa104e903ee0b88e6d02e2000c6b981751d3a048488340eda48a0d647ac40c19fb6032406880cf01da3e1c7e78fd9055a030471181051ae600ec048818301ce14f477d81df133103b60fd80ed1ae6041c1da40ed802601c47f140c180263f8c07e80ff1ae63e1c038c53901823f7a02ac4a91fc1005e01c8f588007000c00b8fdf01da388c03880551fba01be00981070d7201b40098fe3095611fc07d8fdb0306039c0378cff0bce046608c84d881f704147c381071fb202440c180131fc6039c15681d50f0101be0098fe308fe060c2b6806f1eb216145bb8fe080df04140df8f8680ab01c40828f8701da388c0098fe300060154227806f08e611dc7f083c3079a100c7ac852f037a3a72037c071020e3f640768e2300263f8c00b8fdf0956060c073806f1f5e1dfc022406f80e2000c0c180d1019a0324658844f00aa14ec29e8533284e482419a806f0dce18d47b69279080a1e442a8812f0aaa17940d8878880e303b471180131fc6005c7ef84ab1ae603ec038412580263f8c07384db023320ec8ad881a81f703b46b98e23030603ec087d16912fd03ee239800301da388c0098fe308ee3f8423f8fdd07860f347ac85830192034406780171fbe03ec7c38fcf1fb212ac0368cb10a7614f43738efb0cde07646c78fe881f735cc00980c11fc503b60098fe30006005c7ef80fd1ae603fc7c380c18a7a181477d4075a25a206a00bc5390007004c7f180d1019a033c7f284ad000617a47c381051f5635cc711801700e3060c0098fe301ce4dcc4bf40178006003c7ef80cd019e03440098fe31fca17a47c38fab1c4632c423b847f1fc23f746ea8e0e801f033406780d100263f8c7f285e91f0e3eac711810b001e3f8403880170d7101c60078fe1019a033c06880131fc617a47c38fab1c4602440828d7300ce042c7ec84ad030601c413d8fd70ce63fa415787851a3216fc92f883e80e3033406780d100263f8c2f48f871f56388c0828d73095a060c073877f110d003e0098fe30bd23e1c06680cf01a23eac71184ad077e004c7f184770306039c6b340039fca000c7ef800f1c4601d47c3810500521ab47f04029820a35cc0858fd90052004c7f184ad0306039c00b84d910721de40878886802f042c7ec81051ae6024403680131fc612b40c180e701a203340648cb108e611fc339866f1fba3f5c1e18e150552005c3e591590f9a45a48ce89f513b601c40ee8efb02e201847ac81251109005e13d82a900da098c9b2820f002e3ebc4db829b01da07740f08f59024a3bea03ac09100da004c7f181830e9e00a40098fe3095a060c03a8d73020e3f641548fd710a220ec8ad84b880eb075c0098fe3095a060c07380d100ea20ec42c84d908e611dc23f8fe11fba17d470a407580ee07ec0c180131fc6456c8b489db02e21d840bc8e9d023a206c8838fdc80533fa40148fd902163e1c036818300263f8c06088b1107620dc07d88570d1601d207dc18322b65492060cf870122004c7f181830e9d00a6048806d00263f8c256818301ce03440668cb1055e03ec3a7883b107220dc7c391690ef220a403c8c21020a01c40f08fdb1eb235cc3568efb0076276c7f0812509de05c4239847f02de3f7419694db215626da007c0031fbe3f940078fe101fa35cc0098fe31fca03040148fdc81832a2441c882b15bd00a67f083bf01fe3e1c0eb81011fb201b40098fe3095a060c07380291fae0a6c6e9402980b63f8407e80131fc600a40388291283e08e2038cd7302323eba014c3bf00263f8c25681831cc1003e0098fe3095a060c07384df01fe3e1c03680131fc612b40c1883b106e456c0148d13001d000e7f2800300e23f840608e230053040401440c19fca000c0388fe1018235cc083802980523f62060c0711fc200a47ec810b018100a615782a900523fa2060c0711fc203040098fe3095a060c07382270ed61dd442b88411009089e03b818308b101c60098fe3095a060c113883b107245a4415877900e23f64080810b020e388c6b9845990e2276a038c18300263f8c65882ad055e0aa47ed8fe91fae01c47118477008a3ebc10c84591fba01844bf8d73020a)) (q (ReplayFast.packedGroup 6 0x3c21384431ae603d402a80711075004e009855d21490156239849100aa136207fc541218503f64d28e2281db35cc0078080802f133c07240138026158400b40839ae6003c038d1690105005e00b81468027004c00b8f468027004c7ee8017001e15ac84e8197030a3e1c6b98efb01e20104076807d00e21dac89f8d1102ae0c24089811b1966006467e8bfb16c23ebc314880281db005c2b581971ae6004c4244071808203c4007800300fa1dac3b68775225a44fc40a884102ae00541f1847300e23f8c93594151fbe0326515927e80e301c44588fe48027004c00b8d5e804f4b547114013823a3bec08f8f59002e432c0138fdf019215ac84e81971f0e35cc3028fe3092e004a064c00f0006158ca468d731fce10cc4ff402780be005c658922d1abe0484013860f1e1d009e1e08da6802f154c00b8fe3004e15542ab80c8804f155c00b8fe30a5e3f74013851b001e000c521948d1ae60104a4a876b0eda44fc40a88d307c23f7c00a8f6d0a72292c2a08fe50b7e459c77d4027800610a421b8fdf004e35ca064c52f1fba04c4007847b08fe11f47118e7f1ae610dc5118e811491005e0078003002e14bc064855324d613fca0a8fe5137e0b1445085570bc22902064c017000612f42a984fe808f531c8484045850228ca00bc4730a36003c0018cb1058a14bc6b98fdd0082155c00b80451fbe228446988190eea276c03e8e2301e64a947ec40458a52111425f820d1b3e07a4979818d0cd242dc94b94b31fed005e7ee82c51ae6005c7c34039877e12c473089da802f1ee40788041001e01f43b5876d227e205446983e11fbe00542a081571df5003e01c8e23008e35cc07480670122005c7f1800f1f0e05c40018607041a48640e781e91fb60114213844508963f7c5158fdd0776103c8ad915d05760ab47f486b11fb101160238d73001e3e1c0018171002e3f8c303820d03ce3bec0ba8e9d03d2367c01c8e2319624f4c239818d0ede4a644d78fd90192221c022827b1f5e4e147eb40c9801e3e1c0018171002e3f8c303820d1962011c6b981e71df605d474e876f25323f640a3852f1fba1dec8b492c51fcd011e00b8fe302e2489201cc0171fc6003c7c38171000636dc89d8d7300ce005c7f1899d1fba003c7c38171039e07940f581e903ce3d647f28fdb1df6024c0ba8e9d254a0cdc7ec8473091a03cc1568fe1077a12cc3c183a2802f05c401c8017245235ca00bc017001e3e1c0b88003008e180c1064047802e00e40078f8702e207a40f38efb02ea48449528e9c802f03242f380471fbe12ac01c84d1001e3e1c65880cf1ae6430c07a80ed082627ac239805b09b23f7400b883a81db32c485d40cfa1761eea064c03902e248a40078f87000605c410681e71df607a401c8d7302ea3a740c6910c808f00e40b89229007213440078f8702e232c46b9804701923a7419b910d019e124c85d40cf80ae0cdc90b849c819303246b940478072003c7c38cb1008e3a74064c17500eb150477d4047866e443424d90ba807301d40238efb00723f746b981751d3a14bc691407580723f740b880030441011e711800f1f0e079c0b88047248e3a74a238028808f388c0238e9d0d52003c7c38d35255a00a2023c0391fba017c00790bf1f0d00e60b880030072109c21b808d1ae500e67118039001e3e1c02383ab1962180c39d4047801e3e1c0b883ab1962539c7ac81c11d3a1dbc39d4039807235cc7ec8e23008e11fc3bd882d1076221c32f827b1fd23f5c33995351fc1011e0878d728073388c06480531f5e3f9c3138039008e11247ef403982e200e2023c47f008e0eec1f18075102503260b880c8818f12bc2568fe920423f92007c1710006003c6b980c71df605cc8ee8e9c8193000c89740c79fce05c40078d73018e48947f140c78a8239b429e8fdf1fba3f942158d05103501be9148e228073000c046400f83f601dc3b0854100ee07ec0bc8e9d0ec204740b8800f1eb2050c02b8013837e388a007c07703f6138c515800f1fca075c0bc8e9d0ec20474078806702e2000c04d81ed288e1ecc0098e23012207fc7a881b3272a15b41c78fd7018e170415a885b1fd220f491384c91fc6430c7f0847709b1004e04d814d00720e3c4ea8328801f01dc0fd8761001e388c00982f5037e4ad47ac4017a2b649fa009c00f1c4601dc0fd876102e2511c386400f80ee07ec0bc8e9d00ae1d8408e81710285000e06480cd00061b7c0078f87002e388c07e8d73002605c40bc87f51d3a015c1244013802e388c07e8d7300de3f940078f8700263f8c0c18b0f051e1dd200bc0cf1d3a003c7c380ed019a06fc00b40cf801e03060e18f86801f034406680cf1f56042c7118fd901fe3a7400780c1005307047ac400f801e1dec06680cf01a23eac71181051ae600ec07680131fc6039c9558ed3014a3f747f084731c29003e07f8e9d019a033c0688fab1c4604146b9806f1fca060c8ad916913b605d477d85411fbe003c4b5802881ff03b40378fe506ce3d640ee800301fe086c06680cf01a23eac7118091020a35cc01d810b1fb2004c7f1806f1fca12b40c1897f1c7e1db415682af05521de47ed8fe91fae0d5c13a867304ee3b4c7f040ff819a033c0688fab1c4602440828d730076042c7ec80131fc601bc7f284ad03063ebc4bf8e3f05021db415782a90ef2) (q (ReplayFast.packedGroup 6 0x42cc3ba80b91da9009e7ef80151f0e009c7118039213e35ca01cc0111fc2003c1178038804f030423980111fc200547c3847708ea388c45c8fdc802b000c08f8e2300d23f7400a847325a900560378efb002a150402a8027023e388c7ef80712186063c73f407180223f841df915b004e3bb47f14015804e00547f185e901f200447f0883b214101be0098e9d002a009c7f185e901f200447f084b309ba35e441d406980aa009c08f8e23002a3f8c2f480111fc2003c0858f2480ab00540138fe30bd200447f0800f00aa3f7c0348fdd021611246b9406980aa3f7c013811f1c4600547f185e9000601c496a4055884e009c08f8e23002a3f8c2f480f900223f8400183bf00d23f74776915b00a901a60088fe1077e00540138fe30bd203e4259847509b220ec8ad8eec80ab20ec02a4027802a075c0088fe100263a74007806f1fba012c0138069084e11442228d731fbe03c403e916915f101a60098e9d0102009c037801503ae00447f080131d3a01a47ef807915f203ac8a580c7114101a601380111fc2005425981d7012e15040268efb216601a405d91fc81d7009c00a81d700223f8403c8f4515f1031e4dc80fc817703c479240278176004c74e806f1fba012c0088fe1001e009c77d80c71ae615047ef88a10105031e0138efb018e3f640758fd7056a1ac47f440eb804e3bec0638fd900263a740e191951c45031e00182ad05520abc7ed8fd71fd20274913402780de3f740098e9d002a3b640638d73023e388c02780131d3a04540088fe10966003c2138447004e3f7a063d0b30ee202ec0378fdd001e03fa037c01300de3a72060c99d1fc5015602a92d480df267404040159fca14e403780150182047c06390c2819335ac7be87da818300547f2806f0a72004c74e80c11142070c063c04f1c4503067f284c100de17ec00184ff00263a7424b80818386388a00ac0151fc901e607580f11e4a388a00ac5391fbe00447f08013002a3a72037c5391fbe00447f080131d3a109c00ac53d12d6030477d401180de3e1c008811f1c450046040848d1fc601bc7c380111fca17a425680f908e601e490d401181f601bc7c38081091a3f8c23980151fba00447ac809303a2044c06480c7013e000c15380e503ee3f6c15d81c70565044e21484ab00da4fea008c0c9018e02042468fe3002a3f7421484ab00de3e1c07c809f001e000c0f880e5054e14f477d81d300210326040848d1fc600547ee8429095601bc7c380f908e63f942f48118818f02042468fe3002a3f7421484ab00de3e1c07c847300263a7400784c708c63f942f484d9037a20dc7ac88631ea23bea060d0b51db102060408fe3002a3f7400789a51ae6525403c876a810301bc7c380151fba004c74e800f000603242229095269a49ac77889010aba1e944de406f80263a7400a8fdd0096000c0608e2300de12f424688cd0f263f7c21384511fce031c06f81131fd2020444a4113813e0982040cd73001e20943ba8080818f01bc25e80c11c4612343c98427119a3f7c00a8fdd013e004c74e800f000608fc4cf92031fca28ac7ac8efb022e009a037c06f1fc5030e06f8fe31ae603d4033800301863f6c0ef9467018e3fc4aa78fd681870b3c6b786b880df00547ee800f00f21daca4a8d73033601ba03cc0151fba44b489f881b00f23f7a037c06f018300547ee80131d3a030c0cd81131fbe03047f180ef08fe206c25584290382456c7ac883b0656076a089c0c3021f000c08740c3814200547ee800f1ae603a406185391fca0134859877101ff46a47f340c39ae600547ee80131d3a003c7ef88a1052a1dac896913f24fe030c5158ed5101d03060cd9224804f228c3cb882524fd005601380151c45020ea83807c80f314e47f2804d80263a7400785410239009e001950c802b0f0c04f800f0006024401384270882113c2258fdf1ae6259c7f18fe701ea276c25580830ed620ec896840f082a0054320812509923bec29e8fe5023e3e1c0269202804f004c74e800f00f2009c29c85411fca3bec0f08ed521661dc44ed80c11ae501e603c8fe3097a122406487931f0d01e603c8d730226155c736407980263a7408f8f8700520f0c7ef80ff01de003c0098e9d008601f43ba884109561dac896840f002a049477d81ed0a7a3f940368091013e000c09784c901ca013602682a700f23f6a097cfdf0956003c0098e9d008603bc03e876b225a10543208fe6824b003c6c890b3095649144518f591fca47641e64113a692388c0098e9d0183427c06040ff89a2004c74e90c302be427c0608e22804f14e47f28113084e0f0c26290b7269a000c65880ff212a39bc2b686171426009c7f184ff19c61544200402780263a740078003095a150477d833f09ae048401340ff884e1314001848909223f8c71180ef095a048477d8d0d01fd048604880131d3a003c001811503c2448c1538e790181044e29c842700263a747ac8113092207047114113a69a185c84a88ed133503f676c8efa819312f400180c91ae6114427f812101f903260898fdf00263a7403b81250ed644b40e18e2312ae26742c28fdd11420322092c0f100263a7401e8fdf001e08bc03e41138026044c74e4121823e181c7c3411f8026203208ec9971df5046e35d909b0c71044e0de8f58821f11240cd808c821752548de8a8880e3) (ReplayFast.packedGroup 6 0x9bc10e805924e208c43088f611e25046e19e80d8822303647af8abf02a6046c088415381b21554559411ba69e0362088c5a514fa04f428d80d904561c6454882eb060a1fb43d6811106de0dc4550818d06d208dc3c683b10c4207ec6bd8eb9039a19b4690411194fa04f411582eb060a1fb443487e50fe241c4380851b01b2241c08889ff0116051c186830f1a42054c2ad840d0e0e2adc0208abb0e8a16f41af82452ad904462b180d880d30bd4034839a81b3056455e8a7d016208ac0c08ab902222a848bf87e520e21fe40c1800d15221bf408d8abf06e2533c06c8742830729f48bf87ef1136364ca87871b157e2a4437d94df157504460c08ab9157a0564058822b15621ba417292870c220f4c030811114ce08c485e8b5283032af40ac8a7d016208ac00c8f6d001a2afc6c980bf1541056655e8a7d02b2003454880191572057e97a822b1f5905665ae8a7d157a461444887e702b22ae47fc8ab325e6055c5504159957a29f48c2888f20e25384533836d05c6478455b890909ce1f4c55a41578e2a45fa0aac00d23090536171836b04de053417d8bf4829b1a34977414b9a5a06d2067c0cf25e904be7d08121024a112c9434125a9323e8426189ef149e4f4c8e989c10d2e1a341cc412184524a1a08fcd7712de2b4208ed13921164bd497d838b270904460888b5102a903463089439079e11c407180d101c222ba08dd13904ba44a497d4119aa3e244a062c0690189045e73f808d28e6128a08ac2e32479044e1b682e318963e82087c715210903e61428e58809733c42168ce48087010c0258d0a80273864087801304161f82009c5cb135616a4160801328f213e42ec4013821e004c07c410f81c2172c16085a90fbe3dc2009c5cb058216a408781130b1211b42d485cb0582043c08985891c320db439d86d30ea2004c49087a3208619cc1708c3128f1044e36e851921461d42087c5a926b21b5c85d410b8b624c02080c0bf003103fe1a3801881fb42249c1863c81f703ec25984bb20b903ee82c84b520c903e6470928c81eb512431c407180e2478407a80710b62243207ac0f50c2201c437985b10e7603e414c9121020218ec1fe80ae81f301c43e284f10c2235642d88e310e0603e42e880e481f30b9c07ad1e100e103b62d380eb8d0a1d72065c1a90ded01c6308807101961844075944f00e238c407685a913c606bc2eb85cf09e503b671880f501a20384274886081d701c43088e6301d62f0c07680f59ec211c2076c6111c621bcc78d89e3035e0d5474140eb80e21844065c0cb283d01c630886370c2218e42ac861101d6171c2a8851100e103ae30889250de630bc9c390c72399033e3338948818f513472340c38de63e7a060ca7914c608b454c40839bbe2bc203cc079010502eea5c8c9c8173174c50440a986fe378a041c5ad08d6264c344830b062a19f433d8675035e1b8434d826115ea162405482c281031cdc36c836480f311ac03c407d8b4a25ba03cc5ad00f21cec1aa921280f316b436b8e030b1201e403e8d8480f31b5c2d685891c0601e403ec4e509ea3fc46aa86b480f301e42d691c906a101e62d6836b00fa01e4706933912c60b8c04082a5053a02ac1338d5515ea1ada040c0790b5a0dac39d933912c6383403e808104ce0a443a9408185c61b641b58963054239740558f970d6e13941bf407980fa0dac2d6858508c6020439d836b0db20b8c1b08ee106ca3eec05584f500f1020603e846708c6161404f836b0062007c17e8f7b06c20d947dd8fb501560a942d693391a5901f62d6858d13a101e61b582a1054a129413589b680eb42e43c940718b52162498d88fa80df04dc09a8b4280d318440658231046642f4237803680ab0f4c943404d8a0622ea024d08f023500e637086350a6100a62d88eaa804f07a4a6e40158b6202c2009c5cb12420b3c3a840119c523e62007c6fb07e9000e0018427007235cc01380111fc2003c22284411fc63f7407a94950eea210469d4003807235cc0018fdd0f7200547f280131d3a00e46b9803d004e0134859877101d9005629c8026800700e46b9802700223f840098e9d000600547f184bf00923beca808e2301d214e47f284b3024200a2024c541004d00560138075001e00e46b98fe70876004c74e803d01ea01f43b5913f22d2134448f8027078200547c380031daa49140f08f591fca132ca1d80c31cf100e60138015021e3e1a013c0271fbe00547c380111fc2004c74e800f00923f8c01c81871ae6430c01e80f5010500e60248fe31fbe00447f08cb10bce00e402a8e2301de11dc0c0909880ab2694067849b1d2500e60248fe300223f847ef84b11ae6430c01c4049802a3e1c30380151f0e009c0f380030316083201cc0151f0e00447f080131d3a003c01e80f5021601f47ee87751082136423984771172388a013cfdf00223f841df84b1004e00e446c878e807300447f08fdf1df6009c02a896b084e0efc258803900263a7408a806d002a3e1c04b800f00063b540ac88a3248a53fc0e783091fca3d647ed92011f5e012422d882d0eb2084c7eb895322fa0d6c2ee81b680ab00447f083bf096223f201ccefb1fbe00447f080131d3a003c6b9803d0c0200e44b5402780263a7477d80111fc23f7c258800f08e6009c7ee84791c4626946b988a1009649fc01cc821104a))))) (q (q (q (ReplayFast.packedGroup 6 0x5384341914d014b1684542409ba2160ed2031c6f50ad5016e1c2861a80af1bbc7c9403d9286291a019d1a30549009e17189ec803b0bdc17c824f006d00262ab80c305f200240a1800900ba00ca004c36d29aa002406186e30a12009c12b90950cee133401187170aa60a7c21240098186009c371850904ae008c2a8836d0aae1554004808f003a0a2c148806100a6154c01e8e6308e100f611586e305ea19dc343805b1eda015c006809b0b6e00f49f8405b85ea0be40dc80dd0986474c4ec401d81861b8c01380230a12095c004808f04d215542ab82f5003a15441b680b100c6029c4d2805b0aa6015c14680a50cee506438b888d062e0c4c2a78017076502967fa83c70445023e33c86a10cf9018e013855706da0a94417852b0aa6268c031400981860bd4013801d05f20bdc371871706da16ac467894d1de2175c45a80091f6a0a92013c0c305ee0be41b68027131600dc2a9850d0aa224441718b72807b05b419283170f3d009e06186e329fa154c06186e305ee0be42a882f5006e0fac013881d007a14e41e884c7011e08741fb80da813704fc02b408f85ee08ea01ec0c305ee0be401e402781860bdc17c8027007b0fbc11d40278186009c19282f705f200dc1f586e30a820f4406d823a804f061c04788ed0aae030c17b82f9006e0fac11585510dc61c5c1b685090a9e15541e083c90796107c46286770cfa039c343828b05221a5c013803d050617dc1d9403d8d7617dc0848a450051009e17a827706460c4c013800320122d7c2fb809b135a3ac416c803d05560b5c3ee8779014a38e46d08d08830f030c17b82f9006e0fac2a886e30a12500c1e4867d05164f4c35d413386022a12096cd9317a1026e0148057026604fc5f88be917d5023e06182f905ee0bd437187170a121bd404d8037011e07c40b69403030e154c1e08ef10259023e06182f9011d04fe39088db11221f9c12840c3934e0b8c308861f06da2fd433886b480af300c0148b6117960ac4604403380ae2442015c0c325ea1c5c28a816b1bc2154c225803311a204fc49785850ab200c411081ad00560954354422182d60be438b838506720afc16686b8835b24bc2c2855902d60be401887170056095476b8338805724bc0d88e4b006200ac30b90e0805700ac0d6413f8e2e14540b58de1006624bc0f880bf036d030e00f8031047618d4379940e806700cc0618d7c806700cc2298790818700cc0158031027e158453887770a2a0be401880c3287d085e10b821d0bc2347470a949a843b38c41ca845704420872112c61307a1088612a93a30c290876388821d0712403c29e8338843b1b8c31b42179c620e541cb8af50bc2413a10ac2c90d6d009e90880272779084e637873a802f07ac00b420f842e386a105c7ed10d20d7a100c40700b60a920f4d18112162c32037c06f144107861b483651eb60d8a057d221015d07761d485f883b71a041ef848a83b304f45a341d58e621afa0e9c7331d7a1fbca8441cfa2fe2a9a0e3c4d11db5046e2f083970e7d03fe86b810e80d304dc3874029802615540e340138052297403489f9141200a43988a0d0026283c07f8a0b0da204044fe40138052046c00985a1140d071e52e80288237175401440ff941a01a45048215141a00a439889f900d2282435f822b016200a450680ff1406185c4d485d481ff00a428d85a30b2e35dc5009329140900a601480ff0aaa3452014ca0d005227e40348a0914021a0416586c281ff03fc0348a090052280434089f91d02155450640ff80d228240148a010d0227e450186c50d1d00a64fc80ff141a00a45078705038e27dc1b689771bca2814501811b082e27f20e3c029141e071c84589fc838f27e40348a09045a1a0c3f440298e4e03fc50689f900d22824375802913ee1a0c39987ef1b8e42bc4fd402981fe28344bb8a0506da01a44658eab0052281c6e389fb069608744fe40ff93f201a45048019001a03fc5078727230a4d7c44889f707020db46f28a0281ff01a407f8a0880d301c494383d30c2218e41158069140610344fc40698aaa28344fc806902be27ea034ca0d039e01a450789f903a622443f381c7001a1c440ea839325d1075638a82bc838f1bf437d89fb1416183c97a92b9038d074e87387210dfa00344fd4069a5ea2834986889113f208ac33589fd0fce073c50388cb0b4236cc1839085026227ec0e98a010d0a01a44fb41d387f2154c76041cf941a280c7fc89f8838f36bc4fe41c1a51e2fe2090c02d145a4cd409092d9236906fe425890a818b38c406240a990fa02a20dac1370c5506ce4f7833282b31b6c0ac41afa9fa3a0a021c685090900f601e8042800f040c00341878e2610820c2d1150ad500fe01f901083070b3c1634181884e2222096cd8b0259056636a8d3882a716948a2411b827a140c0d48a2912721412088c1350b424d5a06cc0d90ab629f408d8ab3027a3db455f811101b20b9455b856313fe18ac55a824b02a625dc558868125ea2ae20a9cf6d14ce1a143418ab10a462ae2088cf6d0222054a08dc55501b1044655f811114fa1bbc11580d905ca04f418390d702362a44175815914ce08dc0768ab10ac6148c4ff8f3d15690566088822b14fa04f408d8a910e020c1c3f287f920e205645508371299e1d0c12e86871555056606c86f12602242417187091c02) (ReplayFast.packedGroup 6 0x42dc78940eb81d619cc78140eb84ee09ec13c8def1de6039e02c80b481870c5c093911e81374504046c6731e0d014637784eb01d500460288105009e02344c08010811b0144082809b1f3101460448051011a013c75c819b1c81029e517800d0901026e02781971c51025e3e78a8a80bf0b9c2ef401d803a3ccc02f8f1d086a3ce202fc01d1e66109ca398d4108763ce200ec427214e350404b8f1d0782424479c891f0a7214d479b809b1e220d0c0068029003a087c08688cd0c0e046c24a848915d22bdc2c49432803b017c3c8801d2311026e25f83c1216e42442aa80a71e02193c04d80610806122433b409ba1220f042aa90a71a8207d402f8029043e233478884950135029e8538d411912090432d8dc30052183c226821f08021254383809b87523aaa04bc427214e350421c8f38812b35dc3f440938c2224943118fa1082235a4a4c86f321760db497a80f50126219c0d58343070e059c4e080db114a25940ee8591021d024e7fb8f53233d02465b680a31611023e2d081fd0b7e17ba040c6f903fa16fc0a84043811e02040218019122d0206021808102aa0d1c493408f8102010c836930d11fe085c49340819122023c04b87fb01021bd41bd85ab012226bc09240918ff61f44048809501ce1a7447c40818ff61ea405380c3010226146ab894a8103010c00c87fb0f52024c04a809b127e02042d28b25069a0cec50e892a81371ea4049809a8187040402140a7812602444aa8b831375025e448884f0086024c04b80c301f202fc00c80a7139d030e44887fb109e046411587e70126025c09b80bf068e04940618ebb028626244ca8d6d154d04de021801912f242144aa4119909e1fec021813701f2049400c8347023104964aa8d57131d03e642787fb0126025c07c81871aae049208cc0430232030e021800d0ff61f44048809506da039c34e868312be030ca214187909e1fec4c28d5701f104de021810106d2010c0498097139e4b844dd81199bca02c2087c0710c224c5c1f885b4811f04642bf889100e204bc1b4884f0fce1ea404780791bca03e40878136811f184437989af0126024404a8c0d283e0f3c0c3808f0b0237f20c3d41f25ea09cc96c89b7250d04de0498091170625b208cc891109e1ea40498097012204640c38071154e24fc0d6836d068e26546b6898929aa04da0d6c93f25ea24c442787e70fa2024c04b8091012a08ac14383010e621a1436789830af250e42358988830f224408c8071028722443fd8d57150a1ea40498091012a16840e4834f069a07fc174836f278627e209fc071025d04de5c18984824b4b844c440f98126025c07c41198ff6024c04a81191276372449f41198ff6355c3f3810f12c103e64a592e1129d039e02181011262355c49540c38b36253a05ac48d2695029e97089ba80df07dc60240438086156c03740818b4a024c0488b830186072a037c95b00de24d40218091012a02041b489911aae1ffc3ea869d014d020603789350102010c049809701221cec78d85af13a6270c970884d1705020604880950dea1bcc4ad89c313ce039c3eb869c80df010c048809506da29dc4e180e7100201bc4c8826f016a3c6c0408c5d12b606c46a6813d18d902d604980970122274c97088550f5e02d2073c09301221eb405acb8312b5029e03889e6813702445c1406f9aae256a021c04300de248c2b1809b016a029c2aa88dc814f02d4053855f0b2a025c04980e70aee15e436786c10d9614046b685b70dde1bc42aa8709138e4dd492489691bd626144b6836f0ade1fcc187814f0a9e178435381190849039e04988550f5e044205acd61016a030e09b89f8816b04f46b0409b8ac602444a788e31b8e18244b8406f808627844e585550ac62a1456888e902723582021c06f0086026c2b180288167158c4fc409b8136371c04980910166146c6bb905b0b5a02d42af81ff026e07143d590d7108e471429086cf060625141eb8946816b024c0488a851aa225d2059c0b31b8e1554048894b0c1225b2059c55515a1029e2aa894a8137157c0538dc701661abc05a87070e4a026c48e8a3f0db6249412c80c308da24740498091012a03e40738dfb1c4245f433990c50d6502d605986af1b8e1bc40498091012a1c8c5f994e9123a28fc59680c301f2039c6fd8e210b0e02d207cc91d0186024404a8e2d0ce603e2073c0910c86191472986731ba1030e04b80911caa389205ad4b305be293c10a409b8826391404d80b4814f25dc6e381248087256c4f085a100de27cc393809301221bbc053893501861ccc453840b0f5e1f6441a89c30396010c71540c3926a1a1434189b10a46279a053c06f13e61c9c053837b1385029e04980911706102c3d387f91aae264403c89b10d0203144f3406f8126024448a806f12b64bc44c88d570ffe20043ea88330f5a16845c181cb138604c477880430dea16ac85d893480870f4c04b8091012a1a744f3804307f226c2037c06f0ac616840498091012a27e40ff81c90f4e1fe4053893f069e0bcc725893a80df1c1404980970186158c0738555028e04fc6e3937520b601bc2be857b1cf504fe725896081cf030c2b180931aae20043d681111b8e2352061c0910c12158c46440a7870623da052c019001a1a0ca7080a7001a08ac05280b11b521ca43958a8300f229ea053c019001a)) (q (ReplayFast.packedGroup 6 0xb8c37980b90df2127c0a488db20e616dc0f182b713661f143e080a5101229846ff837682931bc437a86870d6643e4276856a81830b8c379807d01721bd456986f9006a1b4c36c80c107420ce40b686f305c6127c48c8a871f161c7c4ea8adc8183003437986d30db20cc419a800306de15044418ccd0c8e2bb2044c6f10de608dc37a8343193a52e406080b900322b4c3528a8680fb0b8c37986f10dea022411b85610d7a32aca5c801915a601f454340898db2186401ac2e301124eb415f86f30dea096412a8021006200d40cb8561029205d46248c4f01720c7c1d68c451886311a0bac56105c605d400681a082eb0b8c37986f1297200a464e8c6b02f205d41d6831f18f106863798cd119560c7c1d68a450171065e37986f10dea036435e840719ca3164564842d19e102262f58107004202242b090c0830f1a0458d418385c627bc19d89cd031a4f041b78385040e43ac02d82610b6e398c35986e115ea49ac99941679a4e2e620aacb2b20d65384829408d8d2e04746e5808c82a304d4542401b84be006c5ce8e2e827f3a8c2f740939d9a024a008c3af10160042090d231040100460088bf88227243c5cd40c58abe031408983a10059044e0168113024203141d3872302a21b8409f863682a3005c3798c110e46390a09fc01718221bcc15c941f0e76123c94d40c58abe005c35d80c5027e4a1c24a852b0572100a09fcdc720b604fc35d801702974a1c244941e827f005c08e86bb00e2293c44f8113802e036ca0f40c580464404a3183ed28c1024e0e78a84804f45fc6ad4017827e371c17189ef08220cec00b923d0125005e09f89ef082252647d084c3255e005c1b680710de64bd411986110e764a1c11485b50bee518c287831c802f0b8c1b689ef0de6439439d8017030603146b488670c46526428c87f7070e009a062c6f306da4394038811308221bcc00b80c506262202062d4990a22009e7b6801722fa1bcc1b6873b0306439401386730b21009e0fb80c50731005e1b686f321ca01c4013801702960b2452792ea8297005c1b686f321ca270403880c993de3e849e980c8802f0db437990e5004e27044f7886701b63e84a4c82c912ca005ca90409b845a026a0a1d0ad0d9e1d7a09bcfef1dce3602094c079016104962d891348247046c448800d0dd221aca21872915c5046e0068720823331040528b3881933e8481b94988087010c064403f808600fa087c0430375041602194be81f7010c6c340eb80861e2a073c04323f9030e0218828817b010c8ae40b580861d6204fc043228502768148d012061026e3418690813327bc87e408d8d2e033a03fcff91855010638d88910fce45fc7fc8bd6807b3fe4567403b8296412200fc139052d007639683811121006e12f845f04fa3eda003c03b003a00f435884b3096e129c13b80410a8219cc0038cbb1986023413c80e71949001e25b84a7096601042a0807f000e0c5c08c4007896e129c25980410a8201fc0c886730cde150c00f9173223e14dc04c86e707661ce47b781910b6e4c0c8438543210245cc88f80990a6e150404f8077096e09dc0f082ff0f42001c121876505a618f4138801b038612044de8a591f06156c2de93f481331cdc1d9401f84ee007c0938129016a1b9c046cc65197609ec661407f8ce6402c13b8fff1c7609e40738fbe808340b42a090150082007c09381290a8633a413b86e70ce2400c13d91bf1c9901062a0901500fe02342a0901519d209dc29b85430082400c13d82791c9a3f2404c8059083101062a18537032215046748671059201046df8fa31ee6051c0de8ec8811b150467482770a6e150c2a88553011a400c33882c92966096c97993d2811b33a413b827b04f239347e48099245e53444548eb280ff00d42a08ce904ee14dc2a1807f200619c4a10825b28360f440668353089634ac7b484fe80ff008c674827704f609e47268fc9245e089492b404183ce414201ec6b5097612dc01d801d0b6e03ec02084a704ee01fc83390330322027c1d683a707423e2c9478fa914e634ac0f680db21de3de4225904d007a06f4768403da99614b401e8e531fa202c42ff407f8a820072020c54119e5007625b84bb00823c9c01d8445020a007406c40418076010413b84a70b6e145c25986b1013a3c2a020c03b096e010407586b11e11010601d86950f8d00f69f69376807712cc25b84ad097602f40618f0d1e523ccc79083c9007a3994046807f007601046f98f19092211042979488811b06641e4809f19064d3429f85350aa619bc09188a91dee4f8c6f9827d011901fe0cc8f31190618fc328864b0caa048c77e809b22621dac03f8439220e3c6201ec131095a12ec79984b71e4212cc7948077021e3bac01e811b269a1584014411b8c7e195477e807b2232026a087c3ad0d75030e2a084b7095a12ec817906120ae33ac0c8811b1ede3dd4337941b024e030c7d28673200a043c2aa8125037a3b2a092d37727c60492087c10f205d046e18b811a824b393c13e8fca823733ac08cc66f2835043e0c8834281f7150407d4105896e12ec79384b31e5e111478884a7033a06642ae8eef1cd6070c6fb8103091a13fa04ec09d1be248bc78b84451e5a03e621c80d8813b11146408277050209ec77a8f05043202743389421020a018407c410583421a5463a40f98782) (q (ReplayFast.packedGroup 6 0x16d44d7876301a1012e5418f6d15c618441e2930d11222114943815f07a61f0c5d64047a50e123ca0f4045808a4c5c06c40458e4e135402a88e48087156c2b185551aee011454180430abe036454a8acf05d60f6c9ee40458aaa157c06c89f914a228d41758d0f07b6031452d4043818a2b7201fcc1b06421a0c593402f87be3af2012c0710ff9001e00b90fe800700fc0218007004a067c0228025000e000c37987370de21bd40458e7f054a28bc0178088808b00940038043033e001c39a808b022e02c2021c00708a2052201ad4f315a100be00386f5032a051a012c0070006009422886ba804b334406c80070e6a1bcc39b86f5004a3334215842f1996333c162909f0ca6084c03b8c92804b0094378806301b2001c39a8737005e332c21a8ccf058a066c1098c930386013c630402f800e1bcc37a94fa804b1bcc37886f5029213dc27880d919a2100466586950301001e012802f000e000c39a86bb0d6a035c92184fb00690096017800700061cd436b86bb0d6a13ec012946f0bb60982012c0030d761cdc00391df005e000c35d84fb0de6178c9e58024807f000c35a40358e960b3c037402f81d6001c29c802f01b21bcc37a8401009500be06c804b08e6001c00186f30de21bd40178cc3029217ec24b856b18ca05c45198277050208f4652402f8de61bd406c8007086200bc27885fd192e00d43df8cf5077212c40218ca7007e05dc29e8c8280871bcc250403f8006331423983790ed6204422d4035992e1bcc37a83c31a9e40e4633402f82921bc437a86f30e6a00bc06c84330ad605c4003853d000613d4244849701821ad46648c8719ee3e5c2588cd9055a077c01f80bb1955001e003817302921bcc36986f10dea1b5c01a8401091213c40238184806b05240b98007006a029c02180450dea1bcc278841c808b001c06c80a7029205cc01a8043087203a464d8173000e1bc437a856b033203640538149006a010c21c87350e6e1e5401a81d7000e1bc437a856b02e205cc36b86d3030a150406c80a70292010c21c807b0ed644fc76a8c86808703a400186f30da61bc437a86d71982325402184f1030a15ac2a08171033231fc6398ed921661dc40e1837922be318c651820f1969010e0748c950da61bc437a86d7008606142b5926b0332040c52b8c728087011402184bb0966339c6f68cdc808703a464a80450a8231fc0bb84e909fa000c6608067017a339c672891f0086334c16780e503de322c0de8c73033200a205ec54118fe05dc2f381d7000633040798067055e030c3d88162808b012c06c4035800e03640b980a702921bcc36986f10dea1b5c01a8c850a8206140b68cec806b33e40018cc701b21bcc37a8433087233b467080e918160f042008c9918d248c423981770089001e0b980a70292000c27d844508961ad40038cc719c233e407992c50ee61f8c4608003198e05d49118cd6800f000c35a844b088a13dc27d84271182053c0ba80071982330c65f83bb096e103c8ad803501e20624648403583c6019c001954f01f632e418f94a0800f019c0798007096e02f46728cd924fe078c1568034817b12dc05e8cd324fe472c96240bd896e03cc0f182ad021d001e079806719b633c466a92c503c60ab48b48de7000e02f20bac31b02fe489a03bc1c300ed05ce0a48173000639c40ba818b09ee000c738810d0e6e0ebc0f9820c82eb000c73886f102ea181c03141758006062c73841738292230422280d9014e33bc0a488c1088a029c00187350de61cdc37a8c7d197a332c60583c1080248c4630903908e6327410982810e1501160228ca882db10b4278840119c1029e053814911821114075c0030d6a1a5462c86f30de21af2053cc57000631340a486f10dea05b42a08c5500da12dc053856b084e13ec22586b518b2314c48f927f244e209462882ad03c603ac07b8c4703ce0982053c6f30dea13dc27880d90802029c62c416d8322313a07dc00303c603ec05e82ad195d058e0eb8c8c8293000c35d410783b22ec2074c6f10dea181c85440c1800603cc0748c5e8177018400186f30e6e1bd411b84a1258e102424b803280ef332c24b8c60809701dc02580a7814e277462a40a7885610cc629407d87be147201ac82501d5000e03e86d3006a000c36a85410cb900d603e803500061b4c36c8335074253b2042c3ad074a4cba03ec03500fa0eb419d831f010a326c64380290e6a1cdc0bb817318b249843ca4085806a01f418f833b075a1bcc378800d00520b8c11b94b9191e31ec0bb817318924984635407d806a334400682e30de61bc411b80ba806b2fcc001c6d529fa00d40018f8b01c6035c03e88c080071bd40018107010a0b8c39a86f30de208dc0c792251cda48a4252849f297232ac0538c6a811352e463540358006041c17187350de61cdc37886f5011200d406091510426029c66840c181c21cdc2e2837f03ee23042b08a3e806b000c04480350da61b6437883a10672067c1a140898e6e1bc40b1816d0686375a03ec89d099a1aca001c6d505ce000ca7e854880071bc403e86f305c608dc37a8003005252e46248c9d075a323c0bc915280070b8c03e80890de608dc0068cab05c601f404486f30dea020c001925d1501000e060807d001a0c2401a86d30db205d41988003074a05220bac00d061200d41d68cb70293) (ReplayFast.packedGroup 6 0x442ab80eb02ca00340fd93c3280e51a43de80f10b6e4ccc2118eb901ca01cc126894080c30cec075401181f603ac0b2833b040e004401082f721f602149d98787015e3b3a008c0eb067603ec2ab8d770236226443488910fce07ec008943f05d202b4115805300c204cc2b085f31b320362056c33b06da02c405681f90a260a92008c0eb0676004417c943e8023081c075833b020a03ec1b68165001a00dc0ac823b016207e4a03856100b60e9406c841f08c2004433b410581f60db44b140fb8aae35dc7b680eb023622443d481fb093e03ec2db874700661ca40818b051a6216ec5428ad1027a28e2081c11b1122211405281030b762c2c598813d11e5040e6bb811b112221143f3800d020503ee2ab80eb03f603ea081ca8515a20464197944281f735dc08d889910d222443f385ef150a2b447668e4881e335dc00680ef827e047c54240eb8ac200fa074c5b10111038e393813a80d301a468a40038006084206bc0031e3503460018f9c8187000c9bf40c1800641ea05ec0031b7102ee001940e814f000c4c6409f80064a3a045c0032175022600189ae8103000c9d34077800642aa02fc0030e75012600186e68087500456940418b5a00ca003c03f002e2fcc001803f250e001c30880d91866052c35d8049008e0702003c03f00824bd40039287007d010601f804125ea000c08e80710c224a1ca0f83c501ea036c8cf8c2f0b560e744d7910b2869010600b803f8082017c02180191eda022c44887e7137a3d3c01f40438aa20064021805f008201dc51b80d90032010402f8043006601dc7b6808b11221f9c52682eb0dfa3db400c808b111e1fc4188889910d241c4448884f010216542dd9477207a2e549a0864d06ea4ed40828831037a35b42ba850708b501de7b68019011622443f386592302277c019801917722eec5cd93710b760da436782e921ed010e00c80411eda022c44887e70086460432c89df173619fc11581288087017c02180771eda0064045889100f20222045d30d1cad0226020801900be3db43f380810112223c9864089811228dc7bb80808113044c01440778a1616ac058926916d1018e07186a280bf155c031801900be01047b6871900ee1bf4044807901161fbc44d854b0e35022e7cd81671b2a21d2044c5b7008201dc37e80630032017c7b6807901121c6c44887e713be37140b3892910e9022638c854a80ef00640208bb1020e3d3a031cf6d003201042ab855d1a3e01dc01985bb172a071c16a405f893e010e02080d90086017c058822b1eda00640318fad1779018e058822b00324c3444887e7126642145dd8ba5176213541bd8b950065017e7b680190086010402f8081261a018c44887e7149902065de815d14bd018e1b680631eda00644de8d1f261a22443f38845007e23cc03fc04f006501de00c8bbb1d3e2b42031c06306f600ca031d30d111e41c45ca8a3b2079017e02080430aae006457280031eda006468f836d1ff22ec402f90e50065017e986889910d2223c8388766809f000c872404380060db439d8015045629dc02080190e3224cc5d8854b2a1d010600c8a86807f2dd44858bb0807b0f6c06c403b80322a3c08d403380662b6c541803b00c62b840218f6d15c601c4536828915b900ee01e803f0076000c085403b808600fc01e904900c62b84058891b03ca01c401d403f80c62b847b68ae300860034020803f00be02c41159511025900fe020803f007a018c5708f6d15c6010c0068bdf00ee013c7b1405fa08200f2020c03d002e0b8c5bf91e100c62b847b680431dfe2d9c3408122807f018c570803d024a02c41158f6d15c61be4021800d14ee010201ec033150a010c0318ae102363db457187271122005c61d838100122b42019c05f008602fc2f3806315c23db401980b10c3a39d409180d1007d00ce01e805f0066010c05f806315c23db457186f9063201ec03f828917be52042ab8a5a80ff018c5708f6d15c61be458e94810aae286a03dce3100f500f60198063007a2b8202fc0330086018c5708009007900ce0018043017e179c0318ae1023622444228f6d15c61c9c5be8b5500fe2dfc1c880a516ce2c0c1b6800921760b8c5b88033004202b448882a100ba097402f86cf05d214841238f530835017e0318ae100863db45718b7101020b8c2f38b7d02362264434879b11221fec184834f069206941b783732422270419d81fb13f2091ca2b85ef02f6017c00240338086018c5708b7f014a2c0c0048b7116fa254408d888f20e222444228f6d15c61be4019900d07ce03640c183db0a4900ce0018b7f014a2c0c17190bb06da254438b811b112e21e47b68ae30df2003401986171e3e2e040b5882300060b8c85d80ab09321adc34386990c92016c12083388067000ca078e3504da00cc249865680ff000c0318ae10bce2df44a88043017e1c5c08d8891108a3db45718727112622b43088453002e2c0c0768b67063201ec5b882b9201a3c8c280851f07a618da03dc4530c2214242d989c91ae901de031807f15c101be00f886480c7371c021405f895a03bc04f404b939a1844731833b076a017c0d78d5d12e5010e025804300322b72027c1350ace296a025c04b0087010c570404b9506010c4568f6d15c6012c058822b002e013c7d68071176e2c4c0228ba0809f000c03880170162)))) (q (q (ReplayFast.packedGroup 6 0x72000c01d002e1be4393801d00261ba4013800125ea08ac0068007023622440058ff91e2a00ac892400d804e000400e80130e4e1ba498b91251ff24c34448800ba26e2982000c01d007200740069185113221a44479071112e209c448884f108a11cc00985a100320d1400884d3011e005403c830900662e5476e903d09ae0aec1bb88071012205c073903500ce0004005806d07ca10f2006c00d002900e630883f101b1009e00985a11b6500760098011003a2b1c2cf8f6d15e221ec0088919029a006200ec011003a3db4578401da61a22644348891109e211400c8013002201e49798033206a2b4a00cc011003200746948011003a006455482ed1eda2bc437c947f0aae282200ec019004e001c08d88910fce055c00e8f6d155d007600c8027003a001c08d88910fce4bd4115830702620c04367801302ae1ba4393803915461e7400b8a64807316cc1fc80391de222ec019401d8032007401d87150cd500ee7b685c8804f006498b8f6d003a009c00692f5045619ac22e40278e4222443f3854722fd007600c8ff91549006600c80270aa6001c00e8017063201ea013c013003a00643748a7f1eda2a3400b804514c100760088a86803329ec0088a871eda2a3400985e71aee3db438e8a8100324c34448884f07e600cc00b8a610d0a148c53f401b8d5e00ca00cc0551ec9004e00d80190026046c44887e7003a2a140ab8aa6803b01c400c401b8032004c08d88910fce01c4542801b15a204f438a83068037006400982f50c22269a00cc01300222a1c57280190b62006c0448aa88037046c44887e70022522c2a88ad2803300445728a870026046c44887e7016208ac11b830722fe04f45548ad306d63aea009c013002200640978ae4803301c45b7803e8027004438c801900e200fc5438a990ad2154c00940199eda00443748a8515ca29bc54b8aeb0e4e03fc0768ac5002b4cb4003401395a61a9400940118032029c00c8027016200541b6811b11221f9c013822b00220074340803b01ae006a01dc11b11221f9c115800d00220074129839115a100760138b65020245fc5e7401184560054171836d0c42007419d876900224f0200ec015004e003408d889100760f7c171810106da017c43787e71ea601349a9801d1eda309444c886913f23b1c01985a9150a47941af401d803a046a026cbd322fe2daa01dc86f247618bc319860d0d023d4c5b54027802a0db400a80c1004e1cf403240278182005400c8621014a34b40568033037201ac148828b0cc2014c00c862100c202949e5804d002a34b408d8891001a08ac91d80ad01061f9c8bf8aa703aa128406c83db109e00eca1b94c700121154013403b8106036400c800d00c2075408d889124760f4c9f2813119be00ec0fd89d880d7020c06c80150032188403080a51a5a046c448800d04564f9491d83d3015a1f9c8bf80c1154e075425083dd07aa2264434884f08e63fdc88983010d9e0bc417780af01be03349d19201026e337c035803b0bda02d42dc882d08b606f42bc40af9fee128488993cb015e2fd41508e0701560982057c0d921360b7457a80dc815b0dac17a807904de3ee2053c0090029029600a836d05c6244402f809d89321aea049c6b7139a0982013cad106021b3c174857911be068c9908026810713b47d0801480cb16b47d8833280c3006400a9041150a0db408d888f20e20b8c0d98de500661f4c7b6811b112221145bd806511e603642b08a58809b0e543888564802b00647b68621002a1a0c052849f0aa24ca403040158032046c44887e702020134532801529164604a00802b826a155c014401580320054310849f020200ac58080830066013408d889910d222443f386210aae15442e9875b0125020e006846b0dda26a428594c700620be436d939111ae0a4c95a8d16805704043108019093e013453280150e4e046c4488845001a3814015862901b2019401991c50526144405c836f11660cec06a402b8c42006424f84ed0202005408d8891109e1f9c04180330b5a11ac868851100560502041c6f907e63b1c04985690171013608086210032127c11b80150236224442787e710de00340418afb009a1b84305862d0c5e1cc41e9809d16020f6c06c84ed21a200cc28181a907e615e43a48092813b15340538756809b04040418afb0c42006424f8237002a003402689a9013a029e019917b1ea9013604181010c42006424f8015023622443f3886f001a2c0405383d307b603642768d7f21a22c1c0199353009a024c2b4859d1a91029e00c811b11222114437800d0c6618bc398933c813b0404496831900323acc1fd8e948107040400c811b11221f9c8bf8a64802b006408d88910fce3db4310801502022c8c041917f161500560528019001a046c44886930d061f444378f6d0c4208dc041849f002a4d4c31984f117220f4c25293991fed021622a80738b1200ca030c00d02aa048a00dcf6d0066046c44986e90b32048c2cb8ac0802303ac3aa8061002203ac00d83851ac9006e2b0819b0406081c03080110aae35dc7b680eb02ca00340fd8073003616dc077401b83f6006c068918f178a02f407880a700660e7c1d280d9001a07ec04281210139021608d889910d222443f3809302064d04698401b874a4fc4211805b1f56254c9e5801b11e901ce0c98203040e) (q (ReplayFast.packedGroup 6 0xac0134053814e040484140278b5e009c0848a8503fe3e0201fc009002703ec009402b8e5208b40518a850212121c2a98022804f028439485930055004e00585b3001202f400080a10e5216bc2c98013004e02b4015c1090055004e00080132092029455381031c2e00fc19d8028807f07fc09a810521b2420a009c0bd035237e43f48090801715542ab800b0aa2154c01480891eda034403e8009000204c4284801112f64fa4009879910ca2a141af81ff01b205f2008c07d0262009c077804d290a3d9c05e806301da032447580ab2429002e00485090aa215542a985570a6200045c6802907a63db4008868300fa004c005860b007e08b4318887710e61fbc8418d4b01e900fe03e8f6d150a00fc0ff80e30e4e230c2db85bb004601cc06480a6802701f400086831eda2e340098065007e038c003805280cb3db40688092802700043418a85154e08b400940539eda03440008683171a014c01f80a70b3e008c6a591d7106616dc2dd80850905014e7b680d100021a0c11693e90b3e014c009c5c30e9a1af2008c55500123db40338551004e01ac03285530aae01f40778011004602b4286850904ae155c0148d75125e068c009811101da1ebc2db886d0bdd00460048f6d00ce1c9c03e80270aa201ac03280010dd614242ab802901de230c1af80bd10ca095c28687a9002235d2084c553009d041e09e8044813b0274044410591ce040c0e640ed819203b2081c04d0146014a05cc55d0aa2156c05c4101826a029a07ac135007d005e2aa8016818301f40028a9b012100ae37581d2802f005c5e384d107a600347b680790e4e00aa00bc555002e026e7b68078802f155404d86bd07f2005c39384d107a600ae015801d13ca006a04dc5550a360402030c0a7015a0184393809a8067032402090e1006601cc01894aa8153040c718861101ea18dc1f490010c72005ca0f919f0182219c054400b8e2e002a081c0170c2218dc07a8639283e08d406492e501fb028404440ed811e01ca06cc43701b1039621d80d881c310cc06c40dd8ada16d206bc56d036d03562b681b88067163c01940c988d600ca060c46d006502ae2ed8032814316ac019409d8b5200ca047c5110065023600b814c80f70d7c87691c4809700340138685014e1a0c0008f6d007e24f402380890066029400680270d061a1400080a700e20c6454280070696023c02583f300f60232025c0c701fe1bfc0068853109e22dc43290eb0e821d6c1b786870052252498f8ebf0096357423281611fe1001e2db80068133242c0534093a7d2000203ec07d0aa203b203ec0c101da4ca406a405d821203f202cc55f0ac6429a027c3d901b1008e26a80d8801b0db401180d70066003c00680d9002e00044f782e31f4252648f0901b09d213f406e84010592039410283b3118e0a8c339869501fe199479d402385c61aec011800d149e005c02c89ef029a0db41718411286a03247ca833b103d008e011804e80b70db424c805e8047003c006836d05c6005c09080231046267435d404f801e0034239805901b2005c000836d13de0b8c02d83db15a20174055854900be053402784990066024c081405d801e2b4402c8d7706da27bc17182a10d76134427a84e50a9201f402a833b033a020c1d9870106de013c42f803280b70db4171805f013a0b8c35d8911002e208c02e82e306da0a8402f85ad00b213d4272805b00fb06344a993c080b706741d988c7130d0166007800d0ad5003e004836d1d760b8c35d82e3001e043479f85570685003e171800d06da003c7b6805925e650d202cd0932216379427f400f86da37940c689c1001a0d0c10382e328690036433805904d20414070826f1ea60db402f82e3001e27040c68e790c06080c0f581e70052003435b8265068619cc45285910066006c03e82b100710036006891106da017c24c886700b209a4082800f1382080c01486030142164c00b800100fa00ac00d86810b99003ea4c8f5301fe219c02c8269020a026407089ef00b6003c1b7800d12220db402f8593002e000437586871f42126403c818700550036433805904d20414070836d13de0b8c00684f71dc6198c1c683b300b615a41a1410593de11a2006c553002e08ac171923d000201f401580150d02003202cc86706da017c4f782e3002e0a8414e87f700b2124c69686568207040c2d9808300aa0d2c022410380c202bc1a580528203154c00a400180022bba012c001004902460008090812f000404b40ff80022bca07dc001297103c60008d3e81df000431240ed80021ff2075c0010d55039e00087c881bb00045f740d5800230b2068c00117cd03060008dda817b000459d40b9800228ba05ac0011e8502c60008c14815f00045d440ad80022ca2053c00116d902960008b58811f00045a5408d80022de2041c001176501f60008ae880f3000457b406d80022cba035c001166d019e0008b3c80cb000449b40618002309a02ac0011871014e0008bd4809b0004590404580022f6a01fc001172500ee0008b1680730004556402b80022b2a013c001161100760008a7480370004545401980022a7200ac00115ad004e09a8544802324bc0d18110801b167c03e400b85ea0122003c5bb003500067b6800b00022a3400e86110032001c95c803a80170074000800b262e00ec546400b811a) (ReplayFast.packedGroup 5 0x2c3428001017a012c036804d29161f9483892f50002003405e80c72872003c34380ce801f00047b6800d00161a1403380ff0dfe02f43a1836f01b5002e000800d017a012c00580b10c221cc497a863704560f4c6fa4001801e0004341800d0039003e0068009001e026c004804b00e200440228aa7020e16ec2b988f308aa210ca63931f20e24cdc07f40118096032c00a400f8c22023c0194009801e03a40078071000202fc00d800306d202e404e8729002202bc05880990a061f94104800901fd004603880011eda000c008806d0076140c1ef815280231ca405e800100fa000c11680110d9a0bac01780828023000411680b90bce01f400181db060a015404180f10fd61f943f687010faa1fc43d6827f1cd207340e582d103f6074407b80b5034e0edc187834302e23822007c00f0006004405e808901ba02a2008c00300363db405f8019002a1a7c3938078801f006c00180bf0032003c1b4805f0082025c03e8ee4801f0da402f801b0006003c00880e6801f0da402f8003001e01b4008c683008e0002007c36900be010400d80bf037e0062005c13d0161002605f8bf28007000c2aa85530016152c2aa800d001608dc2aa800b001a03ec00784d11f8200242d9809f0d75003e2ab8009001e3acc09885510aaa16cc005802900fa00047b6800d25e60044068868312f61384432835f1509003e0058555005201f400480170002000c1e984891eda003497984f101a2531c07f8c350d06012c075806b041607a2004c5550016003c7b680130002154c03e8009009e0182004c07d1eda0004004872901fa034200bc55500163f5400780fa8027002c2aa800f0179002e94385530aaa002c99a85510006155c01480130042009c00b805d00ea2912013c0290d7651cc1a191e912f9008600985570006150c0b781270a4e4bd2009c52b0aae0ffca31800b266a15442a985550006142406980130a8605a483480370c72086c0244013819a021c9e980290d760d0c486897c8017155497a8557001a240a004c0fb2161000e00580030e2e00242848dab00ee08d2005c00307fe4a1a001c555000600c40108509001600242d980b70e2e01dc04080a1138a03540094003801616cc00480bd171a000c11590cd21b6154c2ab80290012028439485b30b5e164c45380c110d2040401581508007002c0508509004e1c5c01f80bf0be2035495a80d7266204ac05d833901be193c001403f86fa0e1c06b4027801616cc00480bd171a000401f8413117a155c01485530012028439485b30b5e164c4538869004e01ac056802b80460d7a013c0a10e52164c3ae90d70aae00a42d985af00a6))) (q (ReplayFast.packedGroup 4 0x31419e800300260db44b1808d028a46cc2af841c80270004006800b001e0d040148139002e168c23980c500250036001801b001a35da00dc0010006003c0628f6d15b21c9c005833d15260bac00d80010006003c7b68ad9001a2b440628ad30d021c9c1a0802900163e8426880568037006c0288a6a8037002c0018042801300040078341001100660008003001e0d0401a833d00162a5c0df80410011005e39786c90d8e3d2400540099d5634cc0044015801601bc1af40139b6a050a008ca6b0d062b4a006c55b0001002e000855b150a157c006802314fe002c03f80011eda156c54280b300062a040da8a8c801700042ad85630e1234cc0058724801b00040018a810ab62a14059855f018a0032007c02d00010036543803d00f5002e39c800980020d0400180c320b63aac1d4800b028e01a40068001068200a40018009150a2b440ad803d018a2b92004c00303fe3a3c68d80f901ca03847428e8b1d0e002429a8539091246b4746807321be0ac42dd8b7a801b00041a0800300d200a40a38dc7154e2a9453d81ff028a3a3c68d80f91a1d002e2af80008013000406284008003000c00680010036002401c800b004a025c7b3400b801a002401c801b000203ec04a800d000202e403e801b1eda01e439380fb153500060068009001a) (q (ReplayFast.packedGroup 3 0x40018d77001e0d04034800d1eda00a419e800b000a00440098007153e2b34004d3df00820022009c001001e0d040018069000a004400680191589001e000800f068200a4005801f10ca000c0348017018a050c6da800721c5004600080031aee03147b6800b15b25004008872715350016000800d001e3db41a08029067a000ca4c808b0d0e00145498ad915822b44380804103fe0c9a002c001001e3e8426880031aee00341a08029000a005456240058002003c1718fa100b2022c13b8341000601a40a3800d022a016c24a803d000a3aa4692888701e60b6c3be400d800200342d1800b001e0d04014813908e6) (ReplayFast.packedGroup 1 0x2156c000800d001e03141a08029067a002c001800515a62a640048ac6800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36401 : (runProg 6 (evenMask 217) (s36401,get4 s36401 0) p36401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7650 u28 28) u116 116),(R u1 Z3 1)⟩,⟨(R Z783 u32 32),(R (R Z4757 u20 20) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1759,Z5681,Z1759,Z1759⟩,⟨(R u108 Z2491 108),(R Z6922 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3823,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1088,Z1088⟩,⟨Z1940,Z6210,Z1940,Z1940⟩,⟨(R u62 Z2789 62),(R Z7072 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4132 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5198 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7226,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,Z4364,Z574,Z574⟩,⟨(R u96 Z1582 96),(R Z5392 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2330,(R Z6816 u116 116),Z2330,Z2330⟩,⟨Z3382,Z7403,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3647,(R (R Z7739 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4784 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),Z5738,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,Z6959,Z2560,Z2560⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R Z1126 u118 118),(R (R Z5103 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1974 u118 118),Z6367,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2858 120),Z7104,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4182 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z5233,Z1376,Z1376⟩,⟨(R Z2159 u44 44),(R Z6738 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7273,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z593,Z4506,Z593,Z593⟩,⟨(R u96 Z1637 96),Z5456,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3446,(R Z7466 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7776,(R u1 Z39 1)⟩,⟨Z917,Z4841,Z917,Z917⟩,⟨(R u108 Z1846 108),Z5842,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2619,(R (R Z6999 u28 28) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z314 7),Z3931,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z6502,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z7145,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z481,(R Z4260 u90 90),Z481,Z481⟩,⟨(R u96 Z1439 96),(R Z5316 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6763,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3232 u64 64),Z7298,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4582,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z5508,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u43 43),Z6869,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,(R (R Z7529 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,Z7826,(R u65 Z71 65)⟩,⟨Z1044,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1898,(R Z6062 u28 28),Z1898,Z1898⟩,⟨Z2665,(R Z7043 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),(R (R Z5170 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2057,Z6618,Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z7176,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z525,Z4315,Z525,Z525⟩,⟨(R Z1496 u125 125),(R Z5361 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6787,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4667,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z5566,Z1734,Z1734⟩,⟨(R u107 Z2444 107),Z6895,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3548,(R Z7591 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7689 u28 28),(R u1 Z7 1)⟩,⟨(R u96 Z803 96),(R (R Z4762 u20 20) u84 84),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1763,Z5691,Z1763,Z1763⟩,⟨(R Z2504 u128 128),Z6934,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3833,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,Z6230,Z1951,Z1951⟩,⟨Z2842,Z7076,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4144 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5206 u90 90),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7241,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z578,Z4391,Z578,Z578⟩,⟨(R u96 Z1586 96),(R Z5401 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2342 u125 125),Z6824,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,Z7416,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7746 u28 28) u116 116),(R u65 Z27 65)⟩,⟨Z859,(R Z4791 u90 90),Z859,Z859⟩,⟨Z1819,Z5761,Z1819,Z1819⟩,⟨Z2579,(R Z6972 u28 28),Z2579,Z2579⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨(R u7 Z1132 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6390,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2863 117),Z7120,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4188 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨(R u108 Z2166 108),Z6742,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7278,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z609 14),Z4524,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1644 96),Z5462,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u126 Z2377 126),Z6853,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7473,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7800,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4847,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1853 108),Z5974,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2635,Z7011,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3979 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z6526 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z7152,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4274 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1469 u30 30),(R Z5322 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2233 107),Z6772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3255,Z7307,Z3255,Z3255⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4588,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,(R Z6883 u116 116),Z2429,Z2429⟩,⟨Z3519,Z7546,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,Z7834,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5062 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z6090,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,(R Z7051 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4023,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5176 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u120 Z2064 120),Z6630,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7195,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z532 107),Z4328,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5366 u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 Z2286 108),Z6792,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3341,(R Z7359 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),Z4688,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,Z5655,Z1741,Z1741⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3566,(R Z7596 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7698,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4768 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6939,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5090 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1957,Z6306,Z1957,Z1957⟩,⟨(R Z2850 u56 56),Z7083,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z386,(R (R Z4160 u20 20) u84 84),Z386,Z386⟩,⟨(R Z1365 u28 28),Z5212,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6726,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3057 121),(R Z7256 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4415,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1591,(R Z5411 u90 90),Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z6832,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z7437,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R (R Z7752 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z897,(R Z4798 u90 90),Z897,Z897⟩,⟨Z1825,Z5768,Z1825,Z1825⟩,⟨Z2585,Z6983,Z2585,Z2585⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2914 120),(R Z7129 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z440,Z4199,Z440,Z440⟩,⟨Z1389,Z5276,Z1389,Z1389⟩,⟨Z2187,Z6748,Z2187,Z2187⟩,⟨(R u62 Z3191 62),(R Z7285 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z644,Z4547,Z644,Z644⟩,⟨(R (R u96 Z1655 96) u128 128),Z5467,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u126 Z2388 126),Z6858,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z7502 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R Z7810 u116 116),(R u65 Z63 65)⟩,⟨Z961,Z4860,Z961,Z961⟩,⟨(R u108 Z1862 108),Z5994,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2656,(R Z7020 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),(R Z3988 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5150 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2030,(R (R Z6562 u28 28) u116 116),Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z7157,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z496,(R Z4284 u90 90),Z496,Z496⟩,⟨Z1476,(R Z5329 u90 90),Z1476,Z1476⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6779,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7311,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4628,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5534,Z1706,Z1706⟩,⟨(R u107 Z2434 107),Z6887,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3528,Z7551,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z5067 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,(R Z6131 u28 28),Z1919,Z1919⟩,⟨(R u117 Z2758 117),Z7056,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4046,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R (R Z5182 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2070 120),(R Z6646 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7203,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,Z4339,Z546,Z546⟩,⟨Z1566,(R Z5374 u90 90),Z1566,Z1566⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,⟨Z3355,(R Z7375 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),Z4730,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨(R (R Z2479 u44 44) u64 64),Z6911,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7716 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4774,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1793 107),Z5725,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2547 121),Z6950,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R (R Z5096 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1965,Z6338,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7092,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4168 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5221,Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z6732,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7267,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z588 108),Z4474,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1605,Z5421,Z1605,Z1605⟩,⟨(R u62 Z2356 62),(R Z6840 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3433,(R (R Z7451 u28 28) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R (R Z7761 u28 28) u116 116),Z35⟩,⟨(R Z913 u84 84),Z4815,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,Z5788,Z1834,Z1834⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6993 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z3895,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6450,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z7135 u28 28) u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z456,(R Z4254 u90 90),Z456,Z456⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6757,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7292 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4566,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨Z2403,Z6863,Z2403,Z2403⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,Z7820,(R u65 Z67 65)⟩,⟨(R Z968 u84 84),Z4867,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z6022 u116 116),Z1893,Z1893⟩,⟨(R Z2660 u116 116),(R Z7036 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5156 u20 20) u84 84),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2052,(R Z6594 u116 116),Z2052,Z2052⟩,⟨(R u121 Z2953 121),(R Z7170 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4306 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1485,(R Z5338 u90 90),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,Z5545,Z1724,Z1724⟩,⟨(R u107 Z2439 107),(R Z6891 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z159,Z3789,Z159,Z159⟩,⟨Z1077,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨Z1931,Z6174,Z1931,Z1931⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7061,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5193 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,(R Z6702 u116 116),Z2074,Z2074⟩,⟨(R u57 Z3019 57),Z7212,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,Z4347,Z557,Z557⟩,⟨(R Z1578 u32 32),(R Z5380 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2320,Z6811,Z2320,Z2320⟩,⟨Z3373,Z7382,Z3373,Z3373⟩⟩,⟨⟨Z754,(R (R (R Z4752 u20 20) u84 84) u90 90),Z754,Z754⟩,⟨Z1755,Z5667,Z1755,Z1755⟩,⟨Z2484,Z6918,Z2484,Z2484⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7667,(R u1 Z4 1)⟩,⟨(R u96 Z790 96),(R (R Z4758 u20 20) u84 84),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1760,Z5685,Z1760,Z1760⟩,⟨(R u108 Z2493 108),Z6923,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3824,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1095,Z1095⟩,⟨Z1945,Z6214,Z1945,Z1945⟩,⟨(R u62 Z2790 62),Z7073,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4136 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5200 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z6718,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7231,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z575,Z4379,Z575,Z575⟩,⟨(R u96 Z1583 96),(R Z5395 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2332,Z6818,Z2332,Z2332⟩,⟨Z3384,Z7404,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7741 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4787 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),Z5741,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2566,(R Z6961 u28 28),Z2566,Z2566⟩⟩,⟨⟨(R u14 Z267 14),Z3874,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1127 u118 118),(R (R Z5104 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1975 u118 118),Z6370,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2859 120),(R Z7105 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4183 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5234,Z1378,Z1378⟩,⟨Z2161,Z6739,Z2161,Z2161⟩,⟨(R u108 Z3107 108),Z7275,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R u96 Z1638 96),Z5457,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2365 62),Z6848,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3447,Z7468,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7777,(R u1 Z40 1)⟩,⟨Z932,Z4842,Z932,Z932⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨Z2620,Z7001,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3935,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z6506,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z7146,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4266 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5317 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6764,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3233 u64 64),Z7299,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4583,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),Z5522,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u43 43),(R Z6872 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3758,(R Z7830 u116 116),Z87⟩,⟨(R Z1046 u53 53),(R (R Z5058 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,⟨Z2668,Z7046,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),Z4019,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5171 u20 20) u84 84),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2058,(R Z6621 u116 116),Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z7178 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4316,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1497 u125 125),(R Z5362 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6788,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),Z4672,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨(R u107 Z2446 107),Z6896,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3550,(R Z7592 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3611,(R Z7690 u28 28),(R u1 Z11 1)⟩,⟨(R u96 Z804 96),(R (R Z4763 u20 20) u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1764,Z5692,Z1764,Z1764⟩,⟨Z2507,Z6935,Z2507,Z2507⟩⟩,⟨⟨(R Z191 u84 84),Z3835,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1103,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1103,Z1103⟩,⟨Z1952,Z6262,Z1952,Z1952⟩,⟨Z2843,Z7077,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4148 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R Z5207 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z7242,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4392,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u96 Z1588 96),(R Z5402 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2344 u125 125),(R Z6829 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7421 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7747 u28 28),(R u65 Z28 65)⟩,⟨Z864,(R Z4793 u90 90),Z864,Z864⟩,⟨Z1821,Z5762,Z1821,Z1821⟩,⟨Z2581,Z6975,Z2581,Z2581⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R u7 Z1135 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z6394 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2864 117),Z7121,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4191 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R u108 Z2173 108),Z6743,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7280,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,Z4528,Z625,Z625⟩,⟨(R u96 Z1646 96),Z5463,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u126 Z2380 126),(R Z6854 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,(R Z7481 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R Z7801 u116 116),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4848,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1855 108),Z5978,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2651,(R Z7014 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3980 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4275 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5325 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2234 107),Z6773,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3257,Z7308,Z3257,Z3257⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4623,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2430,Z6884,Z2430,Z2430⟩,⟨Z3521,Z7547,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5063 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u117 Z1905 117),Z6114,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2689 u20 20) u56 56),Z7052,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4026,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5177 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2067,Z6634,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7197,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4330,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1535 126),(R Z5368 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2294 108),Z6795,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3351,(R (R Z7360 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z4692,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5656,Z1743,Z1743⟩,⟨Z2469,Z6901,Z2469,Z2469⟩,⟨Z3568,(R Z7603 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7710 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4769,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z5712,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),(R Z6944 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R (R Z5092 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1959,(R Z6310 u28 28),Z1959,Z1959⟩,⟨(R Z2851 u53 53),Z7084,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z387,(R (R Z4162 u20 20) u84 84),Z387,Z387⟩,⟨Z1368,Z5214,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6728,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7258,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u108 Z585 108),Z4416,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1592,(R Z5417 u90 90),Z1592,Z1592⟩,⟨Z2348,Z6834,Z2348,Z2348⟩,⟨Z3427,(R Z7442 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R Z7753 u28 28),(R u65 Z32 65)⟩,⟨Z909,Z4803,Z909,Z909⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨Z2586,Z6985,Z2586,Z2586⟩⟩,⟨⟨Z296,Z3882,Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z6411 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7130 u28 28),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z447 14),Z4206,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6749,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7286,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4548,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5471,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u126 Z2391 126),Z6860,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z7503,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R Z7815 u116 116),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z4862,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1867 u116 116),Z5998,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2657,Z7021,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),Z3990,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5151 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2035,Z6570,Z2035,Z2035⟩,⟨(R u121 Z2949 121),Z7158,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z499,(R Z4288 u90 90),Z499,Z499⟩,⟨Z1478,(R Z5330 u90 90),Z1478,Z1478⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6780,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7313,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4643,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨Z2435,Z6888,Z2435,Z2435⟩,⟨Z3530,Z7558,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z5068 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u117 Z2761 117),(R Z7058 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4048,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5185 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z6650,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7208,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,Z4340,Z547,Z547⟩,⟨Z1568,(R Z5375 u90 90),Z1568,Z1568⟩,⟨Z2316,(R Z6808 u28 28),Z2316,Z2316⟩,⟨Z3357,Z7377,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),Z4731,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,Z5664,Z1751,Z1751⟩,⟨(R (R Z2480 u44 44) u64 64),Z6912,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3574,(R Z7616 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7725 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4776,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1796 107),Z5726,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2548 121),Z6952,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R (R Z5097 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1968,(R Z6342 u116 116),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7094,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4170 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,Z5223,Z1373,Z1373⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7270 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z590 108),Z4482,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u96 Z1633 96),Z5425,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6841 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3437,Z7454,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R (R Z7768 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4820,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1837,Z5817,Z1837,Z1837⟩,⟨(R Z2611 u118 118),(R Z6994 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3911 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7138,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4255 u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u96 Z1426 96),Z5301,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6759,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7294,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z651,Z4567,Z651,Z651⟩,⟨(R u1 Z1663 1),Z5488,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6864,Z2404,Z2404⟩,⟨Z3498,(R Z7520 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R Z7821 u116 116),(R u65 Z68 65)⟩,⟨Z969,Z4877,Z969,Z969⟩,⟨(R Z1894 u53 53),Z6030,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2661 u116 116),Z7037,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R Z5165 u20 20) u84 84),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R Z2053 u56 56),Z6602,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7172 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4307 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1487,(R Z5339 u90 90),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6784,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3322,Z7325,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4652,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5549,Z1726,Z1726⟩,⟨(R u107 Z2440 107),Z6892,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,(R Z7588 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1079,Z1079⟩,⟨Z1935,Z6178,Z1935,Z1935⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7062,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R Z5194 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2075 120),Z6713,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4348,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1579,(R Z5381 u90 90),Z1579,Z1579⟩,⟨Z2323,Z6812,Z2323,Z2323⟩,⟨Z3375,(R Z7390 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4753 u20 20) u84 84),Z758,Z758⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,⟨(R u108 Z2485 108),Z6919,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,(R Z7641 u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7668,(R u1 Z5 1)⟩,⟨(R u96 Z794 96),(R (R Z4760 u20 20) u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1761,Z5686,Z1761,Z1761⟩,⟨Z2495,Z6924,Z2495,Z2495⟩⟩,⟨⟨(R Z188 u84 84),Z3825,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1098 u30 30),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1949,Z6222,Z1949,Z1949⟩,⟨(R u62 Z2792 62),Z7074,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4142 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1312 u28 28),(R Z5202 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2091 57),Z6719,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),Z7232,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4383,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u96 Z1584 96),(R Z5396 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2336,Z6822,Z2336,Z2336⟩,⟨Z3385,Z7410,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7742 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4788 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5746,Z1814,Z1814⟩,⟨Z2573,Z6965,Z2573,Z2573⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R Z1128 u118 118),(R (R Z5105 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1976 u118 118),Z6374,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2860 120),Z7107,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4184 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5250,Z1379,Z1379⟩,⟨(R Z2162 u44 44),Z6740,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7276 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z605 14),Z4514,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1640 96),Z5458,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6849,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3449,Z7469,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7780 u116 116),(R u1 Z41 1)⟩,⟨Z935,Z4843,Z935,Z935⟩,⟨(R u108 Z1849 108),Z5962,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2623,Z7002,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z316 7),Z3947,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z7147,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4267 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1447,(R Z5320 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2226 107),(R Z6769 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3234 u64 64),Z7300,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z674 14),Z4584,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u65 Z1694 65),Z5524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u43 43),(R Z6876 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,Z7536,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7831,Z88⟩,⟨(R Z1049 u53 53),(R (R Z5059 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),Z6074,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2669,Z7048,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z333 71),Z4020,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),(R (R Z5172 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2059 120),(R Z6622 u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2963 121),Z7181,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4322,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1498 u125 125),(R Z5363 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2279 108),Z6790,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3337,(R Z7353 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4674,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1737,Z5580,Z1737,Z1737⟩,⟨Z2451,Z6898,Z2451,Z2451⟩,⟨Z3563,(R Z7594 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3612,(R Z7692 u28 28),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R (R Z4766 u20 20) u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1771,Z5696,Z1771,Z1771⟩,⟨(R u57 Z2509 57),Z6937,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z192 u84 84),Z3854,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1105,Z1105⟩,⟨Z1954,Z6266,Z1954,Z1954⟩,⟨(R (R Z2848 u53 53) u56 56),Z7079,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4150 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),Z5208,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z6724,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7252 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z580,Z4396,Z580,Z580⟩,⟨(R u96 Z1589 96),(R Z5406 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2345 u125 125),Z6830,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,Z7427,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7748 u28 28),(R u65 Z29 65)⟩,⟨Z882,(R Z4794 u90 90),Z882,Z882⟩,⟨Z1822,Z5766,Z1822,Z1822⟩,⟨Z2582,(R Z6980 u116 116),Z2582,Z2582⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2865 117),(R Z7126 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4192 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨(R u108 Z2175 108),Z6745,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3181 62),(R Z7281 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z638,Z4530,Z638,Z638⟩,⟨(R u96 Z1649 96),Z5465,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2382 126),Z6856,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7489,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7802,(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z4849,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,Z5986,Z1857,Z1857⟩,⟨Z2652,Z7016,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3982,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5147 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6542 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7155,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4276 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),(R Z5326 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2235 107),Z6774,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7309,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4624,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u65 Z1703 65),Z5531,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,⟨Z3524,Z7549,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5065 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z6122,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7053,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4030,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2068 120),Z6642,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7200 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4331,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5371 u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,⟨Z3352,Z7370,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5658,Z1744,Z1744⟩,⟨(R (R Z2475 u44 44) u64 64),Z6909,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3569,Z7605,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7712,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4770,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),Z5715,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),Z6947,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R (R Z5094 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1961,Z6318,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7085 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4163 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6729 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3059 121),Z7265,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z586,Z4419,Z586,Z586⟩,⟨Z1597,Z5419,Z1597,Z1597⟩,⟨(R u62 Z2351 62),(R Z6837 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,(R Z7444 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R Z7754 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4805,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,Z5777,Z1830,Z1830⟩,⟨Z2596,(R Z6990 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R Z297 u78 78),Z3883,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5130 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6418,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7132 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z452 14),Z4247,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1391,Z5286,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6754 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3205 126),(R Z7290 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4560,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5472,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2396 u78 78),(R Z6861 u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3472,(R Z7510 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7817 u116 116),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z4863,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨Z2658,(R Z7025 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z3991,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5152 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2041,Z6574,Z2041,Z2041⟩,⟨(R u121 Z2951 121),(R Z7161 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z514,(R Z4291 u90 90),Z514,Z514⟩,⟨Z1481,(R Z5332 u90 90),Z1481,Z1481⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6781,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3318,(R Z7318 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1715,Z5540,Z1715,Z1715⟩,⟨Z2437,Z6889,Z2437,Z2437⟩,⟨Z3531,(R Z7559 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z5071 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨(R u117 Z2764 117),Z7059,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4124 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5186 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2072 120),Z6654,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7209,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,Z4343,Z548,Z548⟩,⟨Z1571,(R Z5376 u90 90),Z1571,Z1571⟩,⟨Z2318,Z6809,Z2318,Z2318⟩,⟨Z3359,Z7378,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),Z4732,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u108 Z2481 108),(R Z6915 u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3575,(R Z7625 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7736 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4782,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1799 107),Z5732,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6957 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5100 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1971 u118 118),(R Z6362 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2856 120),(R Z7097 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4171 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,Z5227,Z1374,Z1374⟩,⟨Z2145,Z6735,Z2145,Z2145⟩,⟨(R (R Z3093 u28 28) u64 64),Z7271,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4490,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u96 Z1634 96),Z5449,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u62 Z2360 62),(R Z6842 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R Z7459 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,Z7769,(R u1 Z37 1)⟩,⟨(R Z915 u90 90),Z4838,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1842 u44 44),Z5827,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6995 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z6494 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),Z7142,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4256 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u96 Z1427 96),Z5312,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6761,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3211,Z7295,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z653 14),Z4568,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z6866,Z2409,Z2409⟩,⟨Z3500,(R Z7522 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3755,Z7822,(R u65 Z69 65)⟩,⟨Z1023,Z4883,Z1023,Z1023⟩,⟨(R Z1895 u53 53),Z6054,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2663 u116 116),Z7038,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4011,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R (R Z5166 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2054 u56 56),Z6606,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4310 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1490,(R Z5355 u90 90),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6785,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3323,Z7332,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1728,Z5550,Z1728,Z1728⟩,⟨Z2441,Z6893,Z2441,Z2441⟩,⟨Z3546,(R Z7589 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z163,Z3800,Z163,Z163⟩,⟨Z1082,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨Z1936,(R Z6194 u28 28),Z1936,Z1936⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7069,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4130 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5196 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2076 120),Z6714,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3022 57),Z7222,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4350,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u96 Z1580 96),(R Z5390 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2325,Z6813,Z2325,Z2325⟩,⟨Z3378,Z7399,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4754 u20 20) u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1757,Z5671,Z1757,Z1757⟩,⟨(R u108 Z2487 108),Z6920,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3593,(R Z7643 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R Z7671 u116 116),(R u1 Z6 1)⟩,⟨(R u96 Z801 96),(R (R Z4761 u20 20) u84 84),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨(R u108 Z2498 108),Z6925,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z189,Z3830,Z189,Z189⟩,⟨(R Z1101 u30 30),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1950,(R Z6226 u116 116),Z1950,Z1950⟩,⟨Z2825,Z7075,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4143 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5203 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),Z6720,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z7233,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z577,Z4384,Z577,Z577⟩,⟨(R u96 Z1585 96),(R Z5397 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2339,Z6823,Z2339,Z2339⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7743 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4789 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨Z2576,(R Z6969 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1129,(R (R Z5108 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨(R u117 Z2862 117),(R Z7108 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4187 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5260,Z1381,Z1381⟩,⟨(R u108 Z2164 108),Z6741,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7277,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u14 Z606 14),Z4516,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1643 96),Z5459,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6851,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3451,(R Z7472 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7798,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z4844,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,Z5970,Z1851,Z1851⟩,⟨Z2632,(R Z7007 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3978 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6522,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),(R Z7150 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4271 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1461,(R Z5321 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2232 107),Z6771,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3254,(R Z7305 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4587,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1695 65),Z5525,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2428 107),(R Z6881 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,(R Z7537 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R Z7832 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R (R Z5061 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1902,Z6082,Z1902,Z1902⟩,⟨Z2674,Z7050,Z2674,Z2674⟩⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5173 u20 20) u84 84),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2062 120),Z6626,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7192 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z531,Z4324,Z531,Z531⟩,⟨(R Z1499 u125 125),(R Z5365 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2281 108),(R Z6791 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3339,(R Z7355 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),Z4687,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,Z5586,Z1739,Z1739⟩,⟨Z2454,(R Z6899 u116 116),Z2454,Z2454⟩,⟨Z3564,(R (R Z7595 u28 28) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R (R Z7695 u28 28) u116 116),(R u1 Z13 1)⟩,⟨Z811,(R (R Z4767 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1787 u43 43),Z5710,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2535 121),Z6938,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1107,(R (R Z5088 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1955,Z6294,Z1955,Z1955⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7080 u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4152 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),Z5211,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),Z6725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7255 u28 28) u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u108 Z581 108),Z4399,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1590,(R Z5407 u90 90),Z1590,Z1590⟩,⟨(R Z2346 u125 125),Z6831,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R Z7432 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R Z7749 u28 28),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R Z4797 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1824,Z5767,Z1824,Z1824⟩,⟨Z2584,(R Z6982 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1139 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6406,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2866 117),(R Z7128 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z436,Z4196,Z436,Z436⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨(R u108 Z2177 108),(R Z6746 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 Z3182 62),Z7282,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z641,Z4532,Z641,Z641⟩,⟨(R (R u96 Z1654 96) u128 128),Z5466,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u126 Z2386 126),Z6857,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R Z7491 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7806 u116 116),(R u65 Z62 65)⟩,⟨Z943,Z4857,Z943,Z943⟩,⟨(R u108 Z1859 108),(R Z5990 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2655,Z7017,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z3986 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z6550 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z7156 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4283 u90 90),Z493,Z493⟩,⟨(R Z1472 u30 30),(R Z5328 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6777 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7310 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4627,Z705,Z705⟩,⟨(R u65 Z1704 65),Z5532,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2433 107),Z6886,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3525,(R Z7550 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5066 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R Z6130 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2757 117),Z7055,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4042,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R (R Z5181 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2069,(R Z6645 u116 116),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7201,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z540,Z4332,Z540,Z540⟩,⟨Z1553,(R Z5372 u90 90),Z1553,Z1553⟩,⟨Z2308,Z6801,Z2308,Z2308⟩,⟨Z3353,Z7372,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5661,Z1746,Z1746⟩,⟨(R (R Z2477 u44 44) u64 64),Z6910,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3570,(R Z7610 u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,Z7713,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4772,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z5716,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6949 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5095 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1963,Z6330,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7086,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4167 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z6731,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7266,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 Z587 108),Z4470,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1598,Z5420,Z1598,Z1598⟩,⟨(R u62 Z2354 62),(R Z6839 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,(R Z7446 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7757 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4807,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,Z5778,Z1831,Z1831⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6992 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u78 78),Z3885,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1146 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z6442 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7134 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),Z4248,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1392,Z5296,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6756,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3206 126),Z7291,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4564,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5481,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2401,Z6862,Z2401,Z2401⟩,⟨Z3475,(R Z7512 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,Z7818,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z4866,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,Z6018,Z1876,Z1876⟩,⟨Z2659,(R Z7029 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),Z3992,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5155 u20 20) u84 84),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2048,Z6590,Z2048,Z2048⟩,⟨(R u121 Z2952 121),(R Z7165 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4294 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1484,(R Z5335 u90 90),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6782,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3319,Z7320,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4648,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z5543,Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z6890,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3533,(R Z7568 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨Z1076,(R (R Z5072 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1928,(R Z6162 u116 116),Z1928,Z1928⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7060,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5192 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2073 120),(R Z6666 u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3018,Z7210,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4344,Z551,Z551⟩,⟨(R Z1574 u32 32),(R Z5377 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2319,Z6810,Z2319,Z2319⟩,⟨Z3372,(R Z7381 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4751 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5666,Z1754,Z1754⟩,⟨Z2482,Z6916,Z2482,Z2482⟩,⟨Z3579,(R Z7633 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7738 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4783,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1802 107),Z5737,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5101 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1973 u118 118),Z6366,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2857 120),Z7100,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4172 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5228,Z1375,Z1375⟩,⟨(R Z2157 u44 44),Z6736,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7272,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4494,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u96 Z1635 96),Z5454,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u62 Z2362 62),(R Z6843 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,Z7461,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R Z7774 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4839,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,Z5841,Z1845,Z1845⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z3915,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R (R Z5137 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z6498,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z7143 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z470,(R Z4259 u90 90),Z470,Z470⟩,⟨Z1430,(R Z5313 u90 90),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6762 u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3231,(R Z7297 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z654 14),Z4570,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,(R Z6867 u116 116),Z2411,Z2411⟩,⟨Z3501,(R Z7524 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7825 u116 116),(R u65 Z70 65)⟩,⟨Z1028,Z4893,Z1028,Z1028⟩,⟨(R Z1897 u53 53),Z6058,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2664 u116 116),Z7040,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4012,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5167 u20 20) u84 84),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2055 u56 56),Z6610,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2957 121),Z7174,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4311 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1495 u125 125),(R Z5357 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6786,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3326,(R Z7333 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5560,Z1729,Z1729⟩,⟨Z2443,Z6894,Z2443,Z2443⟩,⟨Z3547,(R Z7590 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1086,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1086,Z1086⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R (R u117 Z2771 117) u125 125),Z7070,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4131 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R Z5197 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2078,Z6715,Z2078,Z2078⟩,⟨(R u57 Z3029 57),Z7224,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,Z4362,Z573,Z573⟩,⟨(R u96 Z1581 96),(R Z5391 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2326,Z6815,Z2326,Z2326⟩,⟨Z3380,Z7402,Z3380,Z3380⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4756 u20 20) u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨Z2489,Z6921,Z2489,Z2489⟩,⟨Z3594,(R Z7645 u28 28),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36401 ok36401)
