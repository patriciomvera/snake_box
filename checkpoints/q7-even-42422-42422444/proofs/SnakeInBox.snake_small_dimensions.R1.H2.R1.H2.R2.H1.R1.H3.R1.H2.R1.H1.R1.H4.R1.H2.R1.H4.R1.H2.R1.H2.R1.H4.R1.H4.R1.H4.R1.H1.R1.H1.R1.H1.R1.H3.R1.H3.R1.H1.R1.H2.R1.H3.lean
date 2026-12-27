import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8043735265026314502172) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 8486403093894271664182) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15973761194) (lf 134702523777060) (lf 15973761194) (lf 15973761194))) (node (node (lf 1663115) (lf 9060171828) (lf 1663115) (lf 1663115)) (node (lf 96768634421388) (lf 1035933474257109032) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750395977) (lf 1144026463994478650) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 101164197216264) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 112155286781963) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 9371900847131911159852) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950549) (lf 7896125307828606435400) (lf 16711950549) (lf 16711950549)) (node (lf 3211535) (lf 7010456384819777716246) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1144034161180262490) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 1008918473160097844) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699579551) (lf 9371972930014716657754) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457357) (lf 1071957877524906022) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 85770967089180) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 8855464061865049227292) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 8265105215404137693238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 134702926594110) (lf 16175194287) (lf 16175194287))) (node (node (lf 385055) (lf 117653515960331) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1008926169741606952) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1008926169741606970) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 130851011411976) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 126450682773515) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 864791188308672564) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439179) (lf 8412724213885960978504) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244315) (lf 10066984982) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1026906483658653724) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1026938369496236084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 1103458883646619656) (lf 6778806339) (lf 6778806339)) (node (lf 3359067) (lf 891809488611885104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 1144000075715018763) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 1035922479140667432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 9371981917422762115126) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713584) (lf 16443621486) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695919) (lf 136347495333895) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 1008900880973856812) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916741) (lf 1117019159478976570) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563509310) (lf 91268860657676) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1515671) (lf 918844284206678088) (lf 1515671) (lf 1515671)) (node (lf 69823350956087) (lf 117653516009524) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 8486529206778466173004) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 10335420442) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777233) (lf 1008892084880834588) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377215173) (lf 1035953265466703924) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542244) (lf 1103463281961631756) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457381) (lf 999907981276201030) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 136348502523944) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 136347495333928) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 963880277192015930) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 87970057289736) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 981884783385329718) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 954857684640153644) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 8486457142587358347328) (lf 16577716439) (lf 16577716439)) (node (lf 3350935) (lf 6272613642368306118676) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1008922873824018516) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287656606) (lf 1080969471201902644) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364451407) (lf 8412697199984778100822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 96768029491236) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454621) (lf 981870486714007580) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 1008906378532044854) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 134700107169812) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 999906875724660804) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 9371900838335818137628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 8412634131997808754742) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1103492970386636836) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 105562176487476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 954875276826345512) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 1026937269984591930) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 104462731952136) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 117653516009479) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 8486484153190006341676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040021) (lf 9371864833728054919240) (lf 2040021) (lf 2040021)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 1117015861950873696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 8486529217773582450784) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244369) (lf 8191246172719034187814) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 85770967138332) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 9150666010240467468316) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893214411) (lf 9371909859828724056118) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735727) (lf 134705074077790) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187975) (lf 119856096297012) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1117012562409111610) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 81373255860236) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256777044239291965446) (lf 136348502523962) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 483373) (lf 963870381587218484) (lf 483373) (lf 483373)) (node (lf 122610245001371) (lf 8486529204579442917448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7010483408616565243930) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 7084324429206577840156) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 1144031961552699444) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 1103469878763061256) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 882809992917844030) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 9060171816) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 100059182432296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 918839882200645690) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186096) (lf 76974940848136) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214731789) (lf 139646432870407) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 1116987273641361452) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1144050653250650170) (lf 1761367) (lf 1761367)) (node (lf 140204310257855) (lf 909828289194442764) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220745) (lf 1008916276754251848) (lf 1220745) (lf 1220745)) (node (lf 69823216672799) (lf 126450682773556) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832738461) (lf 9150666036628746534988) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 91270202834976) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652048) (lf 1116978477548339228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 1080990361923141684) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370116) (lf 1103473177566429196) (lf 134155788370116) (lf 134155788370116)) (node (lf 3457383) (lf 122058139484240) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760605864921497911300) (lf 94561490010123) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1035937872303685690) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1035927979182309430) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 1026915279751823404) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 8265105220901695832128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 8191102047635353419796) (lf 3383707) (lf 3383707))) (node (node (lf 981871590655615114) (lf 1117009264881107028) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 954873077803057204) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 9150593984532266614870) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227973) (lf 7305766427282834440228) (lf 3227973) (lf 3227973))) (node (node (lf 123708011454609) (lf 1080949679992553500) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 1116992771199549494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 134700241387542) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 13288210502) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 112159246352395) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 8486466129995403804700) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477220814650114056) (lf 7896161326730020814902) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826572574767) (lf 134702523793446) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552868493) (lf 109960491499572) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 1035940071326973992) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 1144030862041055290) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 8191246156226359771144) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981046450943836164) (lf 119855827861562) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 8855446056262632734764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867253227720) (lf 8043744296414825070664) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3277077) (lf 891813891356016662) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489035404) (lf 1117019160485757030) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8855473106447699329120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424597) (lf 8781650069469870669862) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 94561892663336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 8412724203990356328502) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 134703328395332) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302667) (lf 125353386082356) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 819749693805723692) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1080987063388209210) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 828747003226963980) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429708439) (lf 139647037456442) (lf 14429708439) (lf 14429708439)) (node (lf 532509) (lf 1035927976698888244) (lf 532509) (lf 532509)) (node (lf 999920078253801626) (lf 9150666034429723279432) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162407) (lf 891813891624452122) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 819740897712701468) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 1080983764853276724) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892579) (lf 1103478674856214536) (lf 1892579) (lf 1892579)) (node (lf 3408225) (lf 12752191550) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 116557292929064) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 112155286732840) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 1008911876090232890) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 7305586267904576503816) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 100059450884107) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 7896026213243641315372) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65427317907479) (lf 8412616123096857378880) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204243140798) (lf 8191246158425383026700) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1515657) (lf 1144024265575612488) (lf 1515657) (lf 1515657)) (node (lf 106115691372703) (lf 900825483422728244) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 8486484175180238897236) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 12349341728) (lf 3473717) (lf 3473717))) (node (node (lf 123705863954589) (lf 8412535038512355262492) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 1144046255204073524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1103489670241091596) (lf 1892455) (lf 1892455)) (node (lf 3309935) (lf 107764890763326) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 94567328596012) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 116553870164008) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 954875276826345530) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 8781397851398063046664) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1144014369970962486) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1144008871808286764) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761493) (lf 8486511185782886891584) (lf 1761493) (lf 1761493)) (node (lf 3260681) (lf 891813891221798932) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1008923973335646294) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 1026930672914726964) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 9150621006130030886998) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260743) (lf 108862657576996) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8265006136212335362102) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 1103490770692259866) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 131950455947275) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 9371927859933582409756) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 8855392018564662329398) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 16443064362) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552966797) (lf 116557292929076) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 963886874261880872) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1035945568885194810) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 111059801817096) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295474325) (lf 123154631229498) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 8855473077860397006892) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 8265123239698251857992) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 8191210135125922136086) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 1144050653854679160) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 15101321437) (lf 8855473108646722584676) (lf 15101321437) (lf 15101321437)) (node (lf 3359063) (lf 855785096081817648) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 1035913685262712860) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 963864884028997672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 9371954895824997842998) (lf 1679437) (lf 1679437)) (node (lf 9372026984762097385646) (lf 16443326538) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433735) (lf 126450682724363) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 918828887084269612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 186922681647172) (lf 1080989262411497530) (lf 186922681647172) (lf 186922681647172)) (node (lf 2089087) (lf 828750301761896460) (lf 2089087) (lf 2089087))) (node (node (lf 1237141) (lf 1008911878707740736) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 105557411708980) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 9371927886321861476428) (lf 14832853205) (lf 14832853205)) (node (lf 3375401) (lf 882790194729222170) (lf 3375401) (lf 3375401))) (node (node (lf 14966579351) (lf 918820090991247388) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1035951066443415604) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 134699301863432) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 107764488208452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 125353386082344) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 123151745187880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 1116998268757737530) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 84671522357256) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 918834388602028086) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 9150404810258172526636) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 8265060184905422045248) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 6125012668180596998164) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1035940073541779532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 981890277923356724) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001951) (lf 8855464092651374805076) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408183) (lf 8191246169420499304480) (lf 3408183) (lf 3408183))) (node (node (lf 12953329821) (lf 900805692213379100) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 918834384642457654) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 16442818572) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441009) (lf 122058542137406) (lf 3441009) (lf 3441009)))) (node (node (node (lf 614411) (lf 100064618266676) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 136347495383080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1026932871938015290) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 109955995090951) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8486421102795223040044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711868617) (lf 8855473088855513284672) (lf 16711868617) (lf 16711868617)) (node (lf 3195149) (lf 8191246162823429537812) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1144031962157006934) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 1144024264971190324) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610245099679) (lf 8486511200076538052698) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490121) (lf 96768163708966) (lf 3490121) (lf 3490121))) (node (node (lf 11208532131) (lf 7896107269240841109532) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 9150449851752004452406) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040878283) (lf 1103489671583268896) (lf 16040878283) (lf 16040878283)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 7822338321638029361206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15973564586) (lf 1103486373316771876) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155085) (lf 3892740107) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 918844280247222312) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 963886874261880890) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 112159514787898) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8412679162496524402732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843413) (lf 8265060189303468556360) (lf 1843413) (lf 1843413)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 1026943869403299936) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1026932871938015284) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194702) (lf 8855473103149164445786) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3490125) (lf 8191210143922015158310) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 9371972895929856196636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175202411205714526218) (lf 8412679167994082541622) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203907735783) (lf 134703329247300) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647215) (lf 119852807651335) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1026940568519524392) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1026940568519524410) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 6272559594774731063308) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 131948912001031) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834533905444192282) (lf 900819985864507444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733373595) (lf 8486511190180933402696) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 6125039693076896153626) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1116978477548240924) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1035945568885194804) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1103463281693196296) (lf 6778806307) (lf 6778806307)) (node (lf 3391835) (lf 8191246178216592326704) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 9060122664) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1080958476085461032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 9150666024534118629430) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792661942320) (lf 5903588682303826657288) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7600842271574581133446) (lf 136348502523956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 1026915279751774252) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804037) (lf 1144040757645852730) (lf 14832804037) (lf 14832804037)) (node (lf 1720444884026638398) (lf 792710505600253964) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416458901) (lf 954873081225707592) (lf 12416458901) (lf 12416458901)) (node (lf 69823216705591) (lf 119852807700532) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 9371972922318135263308) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 90170691190816) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 1026906483658752028) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1080989262411497524) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603336999258325028) (lf 1103466580496564236) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 13289062470) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 136348770959400) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 139646432870440) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 981894675969933370) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 1008906381149601846) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 963864884029112364) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 8855392024062220468288) (lf 14967038103) (lf 14967038103)) (node (lf 3482023) (lf 828750302298767380) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 1026937272333533268) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019871287591070) (lf 1116998268757737524) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451359) (lf 8855419057754612645974) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 855785095276511268) (lf 3309887) (lf 3309887))) (node (node (lf 12953329809) (lf 1008892084880883740) (lf 12953329809) (lf 12953329809)) (node (lf 56630687883331) (lf 1026920777309962294) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 16442884116) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 13153992772) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 85770966892555) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8043744272225569259548) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 8855355989767643299894) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 134701180911652) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017453136398098442) (lf 105557411659787) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 963882476215304232) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 1035944469373550650) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798679) (lf 107761266884616) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 117656804573242) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8855419034664868462636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843401) (lf 8265096218100487585864) (lf 1843401) (lf 1843401)) (node (lf 3178773) (lf 8191102048734865047574) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 1035953267949748324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5570617411) (lf 1144026463994478644) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918370892693662) (lf 8855464099248444571744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3342673) (lf 108862791794726) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 85765799510027) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 9372026939125384740892) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410282221763) (lf 8265123229802647207990) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718439) (lf 2007224) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302673) (lf 123154362794036) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1080989262411497512) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1144034160575987770) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 5682272791614206427148) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 136347495383051) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483357) (lf 981884780365135924) (lf 483357) (lf 483357)) (node (lf 120410684874907) (lf 9371972920119112007752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 7305631313796454940698) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1008926169741606964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 1103472077786349576) (lf 1876195) (lf 1876195)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 105562176487464) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 3892740136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920055308) (lf 954868679756480570) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175186096) (lf 828743704423596040) (lf 16175186096) (lf 16175186096))) (node (node (lf 3288473613) (lf 139647037456436) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 1144008871808237612) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 7527172407557188288576) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773386943) (lf 101164465651724) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1515669) (lf 1026930675263766600) (lf 1515669) (lf 1515669)) (node (lf 96114251527134608856825886) (lf 131948912001076) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8265136760400524181660) (lf 8043744303011894837332) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244337) (lf 96767761055776) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225552) (lf 1144000075715215388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 1117019159478976564) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370084) (lf 1103475376589717516) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539303) (lf 1507408) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9740205152083120300038) (lf 94567328546860) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3020251173) (lf 105557411708968) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 1080973869248479290) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 747672310303211528) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1080963975456096310) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1035922479140782124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 8412679173491640680512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 1144030862041055239) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362592289) (lf 963880277192015924) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862875) (lf 8486529212276024311894) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162439) (lf 104464611000356) (lf 3162439) (lf 3162439))) (node (node (lf 8265006124671624773776) (lf 1116978477548388380) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 1144014369366425654) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 16442900502) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 122059079008326) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 117656804573195) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 9371909845535072895004) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477224663142137864) (lf 8265096208204882935862) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438291535) (lf 1103489671985922086) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 112155286732811) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1080976068271767592) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 981902372551442490) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 108860778528776) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 119852807700491) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 101165136740374) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1026937269984591924) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818512) (lf 9150621011627589025888) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473749) (lf 12349423658) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 963856091224653852) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 864785690750451752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 8486511180285328752694) (lf 14698537163) (lf 14698537163)) (node (lf 17114718383) (lf 16443277380) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433739) (lf 125351036878859) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 94561892728876) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 1117015860944044090) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 7010456379322219577356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429905047) (lf 139646432919563) (lf 14429905047) (lf 14429905047)) (node (lf 434221) (lf 1080963973643681844) (lf 434221) (lf 434221)) (node (lf 990912328639266970) (lf 8486457149184428113996) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211559) (lf 12349292570) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 85765799706652) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1117012562409111604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 134702523547656) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 1071961177267748926) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 117656804573224) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 116553870114856) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120960038027460) (lf 1026926274868150330) (lf 120960038027460) (lf 120960038027460)) (node (lf 974931) (lf 82472499068936) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 100064886734902) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880016) (lf 8264961094718503436332) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65426780905495) (lf 8486403099391829803072) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 108861046964236) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 828750302433935496) (lf 963882479503720524) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 140200686117047) (lf 918839882200645684) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 8855419056655101018196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 104464342564896) (lf 3506485) (lf 3506485))) (node (node (lf 12953329823) (lf 8486322014807327686684) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 1144050653250650164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365639) (lf 1103492968776024076) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342703) (lf 891817185193279550) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 1026915282100977708) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 123151745237032) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 963882476215304250) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 7305676339897124077576) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 105562176487482) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 7822284272944942678060) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101255881) (lf 9371954901322555981888) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 101165002522644) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1035945571099918422) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 1035937872303685684) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 9371981935014948159574) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342663) (lf 11006509092) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 8412580088802280210486) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 16442933274) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 136348502523915) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 9150539923744552026166) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 1103489672657010736) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 116553870114827) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 981901273039798312) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1080981565829988410) (lf 6107603027) (lf 6107603027)) (node (lf 17114783959) (lf 9127460872) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 125351036928007) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 9372026947921477763116) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 8486484168583169130568) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 891795194960723990) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 774704900767809564) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1144030862041055284) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095008) (lf 9371981942711529554020) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408215) (lf 12349472816) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 1116978478555529244) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 981879282806915112) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 8855464076158700388406) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 134705073340496) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 126453166161972) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 954857684640104492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 186922681647124) (lf 1117018059967332410) (lf 186922681647124) (lf 186922681647124)) (node (lf 69826438225983) (lf 7010483400919983849484) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319063) (lf 1035933476472012864) (lf 1319063) (lf 1319063)) (node (lf 35738356244535) (lf 109955995090996) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 8412724216084984234060) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 891797393983979546) (lf 3424553) (lf 3424553))) (node (node (lf 14966841503) (lf 954848888547082268) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1080987063388209204) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1103503963624030216) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 13154844740) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122439) (lf 125353654517800) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 125351036878888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120960037978252) (lf 1144019866924613690) (lf 120960037978252) (lf 120960037978252)) (node (lf 679987) (lf 828750301493461000) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 954863182198259719) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 864785690750566444) (lf 3959857203) (lf 3959857203)) (node (lf 14967038163) (lf 8412634137495366893632) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 6272586620770541846548) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 1080976069815566412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833759) (lf 1008911876090232884) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701903) (lf 9371972926716181774420) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424567) (lf 108862389141536) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 918820090991296540) (lf 15100813469) (lf 15100813469)) (node (lf 47833655337027) (lf 954863182198292534) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 1103472078591655956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457393) (lf 8191246189211708604484) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155211) (lf 100059182432267) (lf 1155211) (lf 1155211)) (node (lf 96768634470564) (lf 139646432919592) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750412361) (lf 1035940071326974010) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 109960223064122) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8855355984270085161004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761481) (lf 9371981922920320254016) (lf 1761481) (lf 1761481)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301))) (node (node (lf 2214830101) (lf 1008926172358901850) (lf 2214830101) (lf 2214830101)) (node (lf 106115624272048) (lf 954875276826345524) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699612367) (lf 8855446081551400173658) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162443) (lf 891813892429758502) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 8412616103305648078876) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 7527172402059630149686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040878251) (lf 134700912476192) (lf 16040878251) (lf 16040878251)) (lf 3219847))))) (node (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 15168258218) (lf 1103489671851704356) (lf 15168258218) (lf 15168258218))) (node (node (lf 80999653353768227677749252) (lf 9328607284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 954873077803057192) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 981901273039798330) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 12349145096) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 116557292929082) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8486466138791496826924) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711852233) (lf 8486421118188385828936) (lf 16711852233) (lf 16711852233)) (node (lf 3260687) (lf 87970996813846) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 1035951068658057312) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 1035940071326974004) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 9150666044325327929434) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178833) (lf 104464745218086) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 85771235524636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 8855473069064303984668) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500754599946) (lf 8486466144289054965814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192058063) (lf 134703463465030) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370723245044590002182) (lf 119855827861556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1026943867054456872) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1035947767908483130) (lf 14295916739) (lf 14295916739)) (node (lf 9372063017957162926262) (lf 828743704692031500) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256632915856606773254) (lf 131948912001035) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532539) (lf 918834384642424884) (lf 532539) (lf 532539)) (node (lf 122610245066955) (lf 9150593976835685220424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 6272613645666841002010) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 774704901304713244) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 1080981565829988404) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024067) (lf 1103464381204840456) (lf 6913024067) (lf 6913024067)) (node (lf 3440987) (lf 108863462883376) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 9328558120) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1116987273641295912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12248998395249496195084) (lf 9372062982216054931510) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 202317723467824) (lf 7305541231908302716936) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187857) (lf 136347495333899) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 1035922479140732972) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295802005) (lf 1117024657037197370) (lf 14295802005) (lf 14295802005)) (node (lf 140204310388959) (lf 96766418878476) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319061) (lf 963880280480464968) (lf 1319061) (lf 1319061)) (node (lf 69823216705567) (lf 123151745237044) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 8855473095452583051340) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7305658338692754096160) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 1035913683047710748) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 1117018059967332404) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848296484) (lf 1103469879031496716) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359079) (lf 111063023091786) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740061023700435124228) (lf 139647037456424) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 783720904639398026) (lf 100059450884136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1008916274136809530) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 90169080578056) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 1026920779927552054) (lf 11879587985) (lf 11879587985)) (node (lf 100067571941522) (lf 981879282807029804) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577650887) (lf 9371900858127027437632) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 1035944471588290644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9371810785588483047582) (lf 1144019866924613684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658223678075989245982) (lf 9150566962934502342742) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 882806693040783396) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 1026906483658801180) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 1035927976698921014) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 1103472078725873686) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424627) (lf 122058944790596) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 8265105201110486532124) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 9150503894947532996662) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 1103503965503078436) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293082253) (lf 109960223064116) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1008918473160097832) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 1080980466318344250) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 7453376393276635529224) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 117653516009483) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 8412724198492798189612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040033) (lf 8486457146985404858440) (lf 2040033) (lf 2040033)) (node (lf 3195157) (lf 91269531746326) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084556) (lf 1080990363466727526) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6644359235) (lf 963886874261880884) (lf 6644359235) (lf 6644359235)) (node (lf 9371950412022486253726) (lf 9150612004428334268512) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375445) (lf 11140726822) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 94561490010152) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 8412697182392592056374) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 16443228222) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433745) (lf 123154631229492) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1026943867054456890) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 6125012663782550487052) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671546515) (lf 136348770959418) (lf 10671546515) (lf 10671546515)) (node (lf 532533) (lf 1008906378532012084) (lf 532533) (lf 532533)) (node (lf 999920078253867210) (lf 9150620998433449492552) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326241) (lf 8191102050933888303130) (lf 3326241) (lf 3326241))) (node (node (lf 12819112095) (lf 9150359765465805717532) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1026940568519524404) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 104465953325118) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221798021) (lf 109960223064104) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 105557411659816) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 963875879145439290) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175186096) (lf 7305577260705321746440) (lf 16175186096) (lf 16175186096))) (node (node (lf 5435957261) (lf 139646432870411) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 819749694074175532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 7822320312737077985344) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271902) (lf 12349177868) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1319049) (lf 1035937874518523976) (lf 1319049) (lf 1319049)) (node (lf 96114251527134608588390430) (lf 136347495383092) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 882806692772347936) (lf 3309873) (lf 3309873))) (node (node (lf 10805829789) (lf 819740897981153308) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 1144040757645852724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 1103478675124649996) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211631) (lf 14899675230) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9731907717) (lf 94561892663303) (lf 9731907717) (lf 9731907717)) (node (lf 3288703013) (lf 109955995090984) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 1117002666804314170) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1080958476085575724) (lf 1499191) (lf 1499191)) (node (lf 14430150857) (lf 8412697187890150195264) (lf 14430150857) (lf 14430150857)) (node (lf 3211529) (lf 8781397857995132813332) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1144030862645379156) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 981894675969933364) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 8855464093750886432854) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211591) (lf 891802891542118436) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 1144000075715264540) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 7527136373262611120182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 1103472078994309146) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408249) (lf 14898937936) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335431) (lf 123154362793995) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 8265123215508996046876) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8412670160794827784246) (lf 13490512069) (lf 13490512069)) (node (lf 13503584177088541343790) (lf 134701315129382) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 112710479093893) (lf 112159514787892) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1008923970718318650) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130775) (lf 8781541966586139164680) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 119856096297018) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 8486466154184659615816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 999900282413105174) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 1144040758250029158) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818464) (lf 9150666047623862812768) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490133) (lf 891806190077001770) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 918828887084204072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 8855446061760190873654) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452495) (lf 134703462613062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695883) (lf 125353654517812) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 864785690750517292) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1144037459110920250) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 7305604284502109274124) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 900825487650652224) (lf 118209782145171) (lf 118209782145171)) (node (lf 434205) (lf 1116992771199516724) (lf 434205) (lf 434205)) (node (lf 999919527894007962) (lf 9371900864724097204300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 8191210137324945391642) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 864776894657495068) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 1144034160575987764) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1103486371437723656) (lf 15504007331) (lf 15504007331)) (node (lf 3473761) (lf 891820490707484740) (lf 3473761) (lf 3473761)))) (node (node (node (lf 188423) (lf 119855827861544) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 117653515960360) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112713499443340) (lf 1035933474257109050) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 828747002958528520) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 864791193073483830) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564863632) (lf 8412535047308448284716) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12618104422856248672326) (lf 7822338327135587500096) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 9395896332) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1008918475777507404) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 954868679756480564) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001999) (lf 9371954912317672259668) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522869) (lf 882793493264105504) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454623) (lf 9150404801462079504412) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 864791188308705334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 134699570298892) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375473) (lf 108864402407486) (lf 3375473) (lf 3375473)))) (node (node (node (lf 221195) (lf 1035922479140667399) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 125351036928040) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 981896874993221690) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7305703361494888349704) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 105557411708939) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8412580083304722071596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950551) (lf 8486529200181396406336) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 12349243412) (lf 3326217) (lf 3326217))) (node (node (lf 2214830107) (lf 1080981567373705302) (lf 2214830107) (lf 2214830107)) (node (lf 106115691323553) (lf 1080973869248479284) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099727) (lf 9372062999808240975958) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408201) (lf 122056797306916) (lf 3408201) (lf 3408201))) (node (node (lf 3422871587) (lf 8855301932278463594524) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 8486367065097252634678) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720617126) (lf 1103472079396962336) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 85770966990876) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514207752328) (lf 9371900852629469298742) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114734831) (lf 134701986218032) (lf 17114734831) (lf 17114734831))) (node (node (lf 7526974222789667537028) (lf 116557561364532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1117010363385823290) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 122054918258696) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 125351036928011) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 9372062976718496792620) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 9150566955237920948296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 85765396955164) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 981902372551442484) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 9372026978707803340900) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 104465416306736) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 1144000075715018759) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 1008900880973791272) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 9371972910223507357750) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 2007120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433759) (lf 131948911951883) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 963864884029063212) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531270608053633044) (lf 1144039658134208570) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 7305631306099873546252) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416376969) (lf 1080969472745799744) (lf 12416376969) (lf 12416376969)) (node (lf 69823350956091) (lf 112155286782004) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 8486511192379956658252) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 8191246166121964421146) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 963856087936040988) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1117015860944044084) (lf 125907840344261) (lf 125907840344261)) (node (lf 55531981545509) (lf 16442785800) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391845) (lf 909835988728627270) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 126452897726504) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 126450682724392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 918844280247222330) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 7305631303900850290696) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 954863185621057590) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 900814488306401324) (lf 3959873587) (lf 3959873587)) (node (lf 14430134471) (lf 9371864829330008408128) (lf 14430134471) (lf 14430134471)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 963886877550231636) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 1026926274868150324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701855) (lf 9371981933915436531796) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 10738073632) (lf 3522871) (lf 3522871))) (node (node (lf 106113677893777) (lf 954848888547131420) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 963870381587251254) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400238163494748198) (lf 134702523645972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1269899) (lf 100064886702132) (lf 1269899) (lf 1269899)) (node (lf 96768634470540) (lf 1008911876090232872) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843434569) (lf 1080976068271767610) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 109955995090955) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9371864818334892130348) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 9372026958916594040896) (lf 2040023) (lf 2040023)) (node (lf 3260685) (lf 9932767252) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 1035947770123173978) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272032) (lf 963882476215304244) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612319) (lf 9150593986731289870426) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195211) (lf 999900283486847014) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 8486403079600620503068) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 7896107283534492270646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 16442982432) (lf 16040681643) (lf 16040681643)) (lf 3416479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8855392004271011168284) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857051963562) (lf 1103490771363348516) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81000833945388945089052676) (lf 105557411659783) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 1026930672914726952) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 1008922871206674490) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800663) (lf 7305766411889671651336) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509587) (lf 116553870163979) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 8855401020266358947884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745097) (lf 9150503904843137646664) (lf 1745097) (lf 1745097)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 1080987064931844192) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1080976068271767604) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194654) (lf 9372063002007264231514) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211601) (lf 891803991053746214) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 85765799510023) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9371981903129110954012) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 9150548930943806783542) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 16443179088) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187979) (lf 119852807651339) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1080987063388209192) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1080983764853276730) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 136347495383047) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 483381) (lf 954863182198259764) (lf 483381) (lf 483381)) (node (lf 122610245066907) (lf 9371954905720602493000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 828750302701420570) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 774704901707366428) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1117010363385823284) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 1103466580228128776) (lf 6913024035) (lf 6913024035)) (node (lf 3473755) (lf 11811815472) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 3892641799) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 1144008871808172072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104460) (lf 900825483422728250) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974510) (lf 630578719991365640) (lf 1974510) (lf 1974510))) (node (node (lf 1140957193) (lf 136348770959412) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 1080958476085526572) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1144046255204073530) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 882806691430170636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416360585) (lf 981894678989979720) (lf 12416360585) (lf 12416360585)) (node (lf 69823216672815) (lf 125351036928052) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 9371981929517390020684) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 8191102054232423186464) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 1080949679992504348) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289221) (lf 1144039658134208564) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 1103472078054785036) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424615) (lf 13557497930) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740205138888510980100) (lf 94567060111404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 963870381587218472) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1026930672914726970) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 792721505079361672) (lf 1035927978913873974) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557187605) (lf 1008900880973905964) (lf 3557187605) (lf 3557187605)) (node (lf 14430036119) (lf 8043744292016778559552) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 7305658332095684329492) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 1080980467862077524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019320927797406) (lf 918844280247222324) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195735) (lf 8412724221582542372950) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 12349374500) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 1035913683047759900) (lf 15101075617) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 1080963973643714614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 134702523662358) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506547) (lf 130855037943876) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 9060122635) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 8412679153700431380508) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477224663142154308) (lf 9371864823832450269238) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826572574799) (lf 16443015204) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479126669) (lf 109955995041803) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 1026932871938015272) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1117009263874179130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 891787498379329544) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 119852807700487) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 8486511174787770613804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040009) (lf 9371900862525073948744) (lf 2040009) (lf 2040009)) (node (lf 3227925) (lf 882806692101259286) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 1080990363735162982) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 9371972933313251541088) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 122056931524646) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 900805696441352220) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 819749693805658152) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698520779) (lf 8855419040162426601526) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 1103490773510832196) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695889) (lf 125351036878855) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 1144039658134208552) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569923) (lf 1035951066443415610) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 6272586616372495335436) (lf 3080313) (lf 3080313))) (node (node (lf 12282159251) (lf 139646432919559) (lf 12282159251) (lf 12282159251)) (node (lf 532525) (lf 1026920777309929524) (lf 532525) (lf 532525)) (node (lf 999920078253867162) (lf 9371981927318366765128) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309861) (lf 91269800181786) (lf 3309861) (lf 3309861))) (node (node (lf 14966595743) (lf 9371720694350722990108) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150469) (lf 1035947767908483124) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 1103475376321282056) (lf 15369789603) (lf 15369789603)) (node (lf 3375457) (lf 999903583229689918) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7231862348606289805445) (lf 112159246352424) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 109955995041832) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 981890277923356730) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974448) (lf 81372987424776) (lf 1974448) (lf 1974448))) (node (node (lf 2214731785) (lf 100064618299446) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880044) (lf 7527091331768779194412) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641372183) (lf 7896107289032050409536) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 891789697402585100) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1515681) (lf 1117002667811340360) (lf 1515681) (lf 1515681)) (node (lf 106115691372719) (lf 139646432919604) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 8412697198885266473044) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 891813892027105312) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 7822239228152575868956) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 1117024657037197364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134155788124324) (lf 134702523580428) (lf 134155788124324) (lf 134155788124324)) (node (lf 3285391) (lf 15973417070) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 94561892663307) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 112155286781992) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1144024264971190330) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 91268592222216) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1116992772475125814) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 1116987273641410604) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711868629) (lf 8412724209487914467392) (lf 16711868629) (lf 16711868629)) (node (lf 3227913) (lf 96766955749396) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 981902375571374166) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 1008916274136809524) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862871) (lf 9371972927815693402198) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227975) (lf 8191246171619522560036) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 7822284278442500816950) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846502) (lf 134702523695130) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424633) (lf 15972810832) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 126452897726475) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 8486484144393913319452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 8486457137089800208438) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332299202606) (lf 16443031590) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112711552835717) (lf 116553870114823) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1144026463994478632) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1026938369496236090) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 909801896888844296) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 123154362794042) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 9371972904725949218860) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 9371909869724328706120) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 12349259798) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1080980466318344244) (lf 13624729795) (lf 13624729795)) (node (lf 193520556703776) (lf 9372063005305799114848) (lf 193520556703776) (lf 193520556703776)) (node (lf 3539285) (lf 108863060230186) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 1026906483658555403) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 954857684640038952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 9150593966940080570422) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452463) (lf 16443293766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302663) (lf 126452897726516) (lf 1302663) (lf 1302663)) (node (lf 62125695639569) (lf 900814488306352172) (lf 62125695639569) (lf 62125695639569)) (node (lf 46734814781461) (lf 1035953265466703930) (lf 46734814781461) (lf 46734814781461)) (node (lf 1999068) (lf 6272613637970259607564) (lf 1999068) (lf 1999068))) (node (node (lf 7896026205551422750854) (lf 963875882433953856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 368669) (lf 1144014369366392884) (lf 368669) (lf 368669)) (node (lf 15101305051) (lf 9150566957436944203852) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 7305793443383040573466) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 900805692213329948) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 1026943867054456884) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 1103490769484300296) (lf 1859779) (lf 1859779)) (node (lf 3490145) (lf 909834889216999492) (lf 3490145) (lf 3490145)))) (node (node (node (lf 319495) (lf 123154362794024) (lf 319495) (lf 319495)) (node (lf 1333091880732491784) (lf 119852807651368) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120960038027404) (lf 1080969471201902650) (lf 120960038027404) (lf 120960038027404)) (node (lf 811091) (lf 7305604282303086018568) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 900819990092513334) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 7896125303430559924288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 5682272796012252938260) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 1026932874287022156) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117023) (lf 963875879145439284) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701911) (lf 8486529211176512684116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 107762877497376) (lf 3359031) (lf 3359031))) (node (node (lf 10805813393) (lf 864776894657544220) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167501956) (lf 900819985864540214) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 1103503963892465676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408241) (lf 12751339582) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 1144008871808172039) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 131948912001064) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1008918473160097850) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 96766150443016) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 105562444922938) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 9371810775139363586092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843415) (lf 9371972915721065496640) (lf 1843415) (lf 1843415)) (node (lf 3178765) (lf 107762072190996) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1117010364392734806) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 1117002666804314164) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612375) (lf 8412724223781565628506) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457353) (lf 93469628776486) (lf 3457353) (lf 3457353))) (node (node (lf 6644097059) (lf 7822320292945868685340) (lf 6644097059) (lf 6644097059)) (node (lf 127008023044291) (lf 8855301946572114755638) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 134702523744288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 85765396856839) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 9371954881531346681884) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 8043744286519220420662) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 16443113520) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046280383705464964) (lf 117656804573236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 981902372551442472) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 1144031961552699450) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 8781650052977196253192) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 126452897726522) (lf 1237015) (lf 1237015)) (node (lf 4228341787) (lf 100059450884148) (lf 4228341787) (lf 4228341787)) (node (lf 122610379350219) (lf 9371927884122838220872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 108861718052886) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 85765799608348) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1008923970718318644) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 9372063014101892137072) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 107763951239216) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 1144000076319801372) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 1026915279751708712) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 9150620988537844842550) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713616) (lf 16443490398) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695903) (lf 131950724382772) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 981879282806980652) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681532436) (lf 1080990361923141690) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640382) (lf 90169349013516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237129) (lf 1144019867529101376) (lf 1237129) (lf 1237129)) (node (lf 35738356211759) (lf 116553870164020) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 9150593979034708475980) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 108861986488346) (lf 3522857) (lf 3522857))) (node (node (lf 53330676293663) (lf 981870486713958428) (lf 53330676293663) (lf 53330676293663)) (node (lf 112713432342661) (lf 1144037459110920244) (lf 112713432342661) (lf 112713432342661)) (node (lf 195719848542276) (lf 1103512759717183496) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424613) (lf 108863999836230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 131950724382760) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 131948911951912) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 954873077803057210) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 720650712538939400) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 918828887084318764) (lf 3691405347) (lf 3691405347)) (node (lf 14967038151) (lf 8265096213702441074752) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 963886874261880843) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287656622) (lf 1035933474257109044) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364451415) (lf 8265123247394833252438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 91270471270436) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938193) (lf 963856087936090140) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151028807) (lf 981884780365168694) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012120989734) (lf 1103489670777962516) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506545) (lf 909834882237677636) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1400971) (lf 3892740103) (lf 1400971) (lf 1400971)) (node (lf 95119165653132) (lf 1026926274868150312) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192783) (lf 1117004865827602490) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 112155286781959) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 8855392013067104190508) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239497) (lf 9372062987713613070400) (lf 15101239497) (lf 15101239497)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 1080983766396960858) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 981896874993221684) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699579599) (lf 8486529214475047567450) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391821) (lf 12349390886) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 8412634117704157593628) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15973761226) (lf 1103473179177041956) (lf 15973761226) (lf 15973761226)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p31157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dde3ee87768f831f743e046db90021b6a3e2c8010f891d963b287d28f5b1d943d6478b8eca1e2a3d5c7ab0fa11cbe3d5872e8e571f3c39546d78ff61b5a32ec7e70cb91b6e3f0865c800f1b6c00346d98db2001a36bc6d7000d1b5636a8006a223033c0299110a0e3015c838508381de0154841510f832a443a85ac05f216940de03f9036886f020421b409f80f6027a2e5c6770b95090602f82408493017c124424580be0912121c05f0485091e02f824684cb01fc132500980fe40221fec06107f904de02e8136813b01ec04e409b80f6026a2e7c6770b9d173633b85cc898f19e4263406f80b601ba359c6750d65059e03e816682cb01f40b2416b80fa05aa1ffc06107fd1006030840087f701841fd501f872e407a808c03f2021444e39481c68e831d0412d5111a1ae0192887c07501da05c40ac509b8b6e00923a4c0d121351d0e3a48742a173067c86790b9038d433e0cf805705e2433a201c061080544362c4858b095214ca3b1c7ab0ec51c763fc871ca21703ac09251098426401a883c4190bd944160fc82208e0b016c01f806e814b1c1405250e580ae43923b9c77301111c463e78710a20707641c0436d86da071a880c0c301be03940c850ff8ed61baa370c05300f21b848784237846e0292838c28d20e1421e3b6877d8ff61df23b7c07f0532030a381c2c90185159635d85648dff029484381268007029437f87030ff21fa4375876f00ce000c1f350fd81be017c14d80c2a1f7103424750f983ce0dfa84fc19f00ea427a87bc58f0929427e07782f1213d43d605782d2a1e700a404450f188be014c1c4840b07d11e163c28490a10b07e413b90848e131c2405250ef80a6049a876c369059943ae19d81c6a1d31bfc05247e38ffa1f8c32e50e780a6093401680648e971bbc3a5474d8b22125211bc74d046d1d863e78760a1cb03bc0ce807706420bc40ac90cf0e431c5c390507d800e029483e86d68ed31fa43b450e383f609f2870c32713b11dce3b980a4a1bf011413a90dd83f60872380c7010149436e14f8646a1b3037c16650d7a142071a83ac1f920e943561938cb8a1a7014c063808500ce434637786faa19f03bc092425986420962866cb79064e31ba865c49d0a9e1462864c54f1b1d41ae02f906aa18f0a741b150c5893612e2861c07704b143061968b3aa17f094c85ec73d0fe51d7e3fe875ea177014c0678197038e049485cc7170e5142de06f82770599426603d80df04ee426285ac29b04811cf63ee873c8dcb1b943ca506b853641aa859d02f0b291e8e3fe87a2a053165481786ac8fdf1fc43f747078e0e02923c7c7fd0f1d1d063a09029057142c60f0837ea15f1a1c2ab86c0a15b06cc1b347ff90021ffc82d50ab88f21622854c327134d429e18c835ea14b1fe43a050a3864e2b2a39ac7e90e69428639486ef8fd21bba84dc057049e426a84fc055014a421c095509d817e0d9a84dc02b00c91be63fd86f8844b197411287baa133011404d508d80ee015c0f9908d04b6425e39990958ff61d0a3a6c74d0e69424e0f083808ee71bfc3fc86f68dc31dcc05286e10e11424638180a4a11f1fa43b7508d83e608ca15ec2bd0149422e04282b90df21d263fd8748a113421c05246dd8dba029238bc7e90e2d421e38b874d8fd21c0a36ec6dd0e090af638382bd0dbf1b7c3a65085808a0872389c7f90e2541d6153805f05fe0902391c7cf0e451c663b587248dbb1b7438c81248e6341d43985083833a0492840c7f90e6141fe18a83808e3f1fec38f476b8ff21daa83ec7fb0e0141ee39281c8a0df03540e380a520de1c920b4c07d02d141e605582cc8e6f1c643e78736a0ef1c4c83ac7f90dd541ce393870d8ff61c32112c8010fc1087e10f800f044905b603e816ca0e307cc118416d81f205b23a3c2b9014a1d1c837c7f90dfd41b605580ad06cd41ae0fc82408fb7201c32086e38dc61f6a834c01100460872833c0e305a1400603e816c86c319f4800435f86c202f41af475d891240c2373c6e70eb9419610182050ce5418e3ca86ad0dcb1b943fa5061a0a61ba637487fea0bf04cc187505d811e116a82dc67d0d811d3e3fe874e8dd31ba43f586aca0b31a2c1f084d4a0af19f43565055a0420092829c6890d811d5e4008756a0a3164c3c787fd0f61413e08c818aa09b127428c504b893612ea824c53b0d6d411e16c822d05e91f963f2865c8f231fc43c850458d221b3a821c78d0f4320043d0504181ca0b3281fc4d50f1a1e664008798a07b0dfc81dc2cb0586030a81cc661201540de1518264a06b14ec2178452a0671af431f87ff10021f52818c6a90b2640be3f787f10f65172633b85c8a05b126425c502b801a00841e74587872e161a814c7f90e8d409e3b890258f9e1c62811c0b501760092810c1fd03fe19ca80fc06108de0fea80ec6470c9e0a7c80dc4790185406607b84b2a02f150422b5015835e1612809c0bd03d5404602d80e300dd403e14f86388b0f020423784368b07161c05f8582a01b198c805c5490d6d40261008264a00f1aac2e087ed0f7b1ff43de50058cc6400e2a086b6a0031aac35f87eb1fff20043ff4ffd8cda19a42f985ed055209027fdc6830d5927d64fa8325066227a24fac9f50656315a7fcc4a5094e00927fbc54f1feb127428b4ff389023fc269fc483091234fa7f8c3e1081d) (ReplayFast.packedGroup 6 0x2b8c1998b40a3db2cfc1998ae0a3d747ac64f8cb5198e31bc24483e11fd147ae8f68c9b191a47a465851dd863634e408286950d22477419a89df13da14344f191e90a1227728eec31b1a72041434a8691169e2d042848b3f23d214345a24d398a1234e288bc485206534e6193832b020a1a5c34a86911a72272c4de89b113760d0c8ed850d138134e60be91eb06360ca419381050d2e1a54348867b03b20df41c08339053a0ab41b380bf0376143488b82c723de34e45938b3723b62ca269cc6910d2a0c9c19483391a72445e5608abd1576476c5654d39855a0a7419c86970d2a1a44349867b058e445c1238d39175247b45d24d398cf647bc69c91dca3df2efc5dd91ed8c161f6c35f4d398cce197c8ed91e317a21e4c3c685ff0dc61e8435b841f0c8a152429e8ff7090a34e28eecb9b17222e5c529855723b947ae193832b064a041434b86950d222c844da8b6516ae0d0c08c8b5523b614345ad51e9a3b6155c8f183390f1e0df43d891e7837a16528f2c59f0b81478e24c84baa3bb08b43058f908f77176c3e287baa3b712648ed417d8d2e1a54348869323ba05f28f0c557215e16548efc7b710114776193832b020a2f345d189c5166204641a18b95093214345dc91dba15e12ec8ecc791100905f63498b49066a0cb44f38c5506361a4c34a8c990d22330c082867b03b204641be8c8b0672126425d878d1ffe05f436051d78d2e1a445a4833506660cb44f38aeb18aa47560ec831b06fa0e0414e82c506ce06cc0db818902a6024c287806e82fb1a5464c8691198619a42a6855f0aae329465785370a5e05f42cd51d38a7e1ada8e8c6970d65473e254852e87af0e5c1fe43cd879a00441eb51cd87220f3a8e5c5530b2947263c787bd0b7e195c25c51c7875a11228e2c4990f1e12e28e1c4a3098d46ee29d867d0b5610bc29691bb0bfd470609991bf8d4613aa8dec5570b2946ee304854d0d7946e633685cb0b9201341c983cea36f0f142e651b58d4604cc18651b38b5617fa8d8c1e106f946be29d842f0a5946b63c7855723571ec42c951a9878217228d3c5af004946962a9851aa3470ef422d51a185460d8a8cfc7ed0d59467629d919b8cee1ada8ccc11b098d465e2d785ad0049465625c83a308b51c0e160870283bf18a406141d183be07440615193858e0dfa8c8c6610c01463e163864ea31b052c0c549218b56172a45cc8b9064e24823d3c7810f4d462e163864aa31301e40399187890a111a8c2d0cb23071e943f786aca303126c28e512f854642b206ec07b01ba030a79ac00d04393c6629d85329e070e3c20a83fa9e03071c8978084833f067c0d0c19d0341067e0cf8f01034a3cd20cfc1a3033e069c78141a18342067c78c4ec381a6031c0688ec2a2ff43fc034517d8062015406491790fc245ee38986f6a2f305e404251778cee08828bac5b10bfd45ce2a18190a2e343fc033516f8a6e15040b3800d013945b601d809ca2d715d4254852ca2d306c407c8164a2cf1a6c3675165810a44bc0e4516383460bc4092417d81e606a40be8164a2c3033401a84410111457e0b28169020214b212ec28d03e60c84178825ca2bb00b4034509b8b72426a8adc54522b319e435b515780f6063a8aac5470d6d0e661cd83990ce51cde17890cf0e6e08c2188d09f079d0976188825ca2a7189c3665151853a03941ba82cca29f126c28b514d8a9e07228a5c29f0d9d45260f790e7228f1cc411851458d3615bc3685143a1a2021a8a0c6310d9941ee389907aa27f16ac2e4513d8c3a180a89dc1bb06b91c9e38f8727038d406e0dd901aa2731cac00351378c7244d62d88604a2670e141f351318c3e030a897c6f90e4d44b684f83d2a24f11e4893501b8556406a895c5ab0c0944a638786faa24f1b2c88b51258882021a891c02900c944860118220a23f4094003511d871e0f3a88dc02307a1446633a86b68f0b1dec3c25117855618e2390c1270e42056a846c73521194456176835ca2171bbc03450fb88ee43ce1c783fc86230c443a250ef8d361b32874c0ef032a1bec37e87170e5604940e382ed06d20d72400c08510021bea869c38f07a506160c286b6a13f0e541c98672a11b06842319090a1171a6c2b786cc90031bbc03247fd8f6e164a3fdc49b0ff30e9c25c43118e6a41c2184c3090cd60c423a0c2850e811fc6039908a8ee701cc3b9423780ae08da370c4670dc1096603b82588fd3034c87d474d88c61d322b2c46d0ac91f9e149909e8fcb01cc86947e1832e442a3eec19721dd1f4e03990f28fa30a34846406980a601a2032c05300c9019e029806680d7014c035415980ea0562118c05704610226039808884b701dc12d415b80ea056a1f4c05907d102160398084884701e421143e780b20f9a1f6c05907d90fae02c83ea846b015c11a423980ae08e2119c057046504ae02a812a824f0154093412980aa04a2092c0550249108603c8420810f01cc043408b80e6022a3e7c4850885097603b825c884b01e421247c78fe21f923dfc7f10f8d1e763f8879c8eb71fc43ad473b8fe21cea3dcc7f10f7d1dfe3fe877e8db31fa436c470f8fd21c3a3bdc7f921d11b563fc86d48ecf1fe43bd47558ece1d5239fc7670e7d1ede3dc87b68f531ee43d4479f8f721e7a3cac7b90f291e0e3dc87828ef31ee43bc47c98fba1f223c0c7dd0f01)) (q (ReplayFast.packedGroup 6 0x1ec03f912b11ca09f413f82ad041619048f289938f721f62477c08100fe182430148638166006c1208139132623bc43188d3845a3dfa442c327108921c63d5807b00fe09fc469888505b2082c438892d0d061aac19a87ed105a1d3c4358ee3820a0baa438c1391dc61aca435c07b00fa07640c447ab90d61eac43842699f263b341348f9aa43f1e6426b521583ce0df2771c08100fe199c3024edf890618fa76ec08100fa14f42984ed98d261aca435c32910d53abe2a08eb69d57079c1c0465d8cba1e5425c4ea78a92115a752c61b0c913a8e7718edd02e63a92412c5371d5d04e609c831b1db2485476f882510d70c9c435482590fa209444ec07b001601fc00d822104fd209691480b3003609041bb837100f601f433b86b7113a06247518824913b041490f86831e4614f435687ed0f1e0c9c44e904b11513a8e7518ea706423aaa914c07b00fe09f2913c07b00fe0b1c13e4edf86363b64469921510e2489c76f882ca44f3ab41059227020a221416c82eb0eaa1fdc7fd522780f601fc03e818906ee09f290ac3290f553c8e03d807d0a8e04640c74eff80f601f477f47ab86662212383c7ab0e0d3b861a183609d5701ec03e8eab1d4d23a6341867f11d13ade040807b08ad3abe040807d0ad614c2751c07f1d5e3a8c0b981771dc13a8e757807b00fe3a8c0b88eb69dff150c0f0818c9daf020403e85391dad3b6690a892c9daf128c2994ead80f601fc13f4eab9d5a0bc476b8eff02f23aaa756c07b00fa3c8c76c81791d593c9603d800b00fe006c35b8edba2ee09fa757c07b00fe01f47578f2502f23b6a89ec27f1e53002c00d82209dcb12a42bb85349d67020403f913c9d4f01ec03e8ea71d653aee34192229d4f3a9c77281771d753ace7598f28a44b484c17b522385ee488635692138dce1fda09cc1392426487e1958825864e209290ec5530a31486e014806721a21f4a43ec32710f948660ec837ca42f01ec03e854303b6063290ac327118d484e76f81391059484637284ba827301ec03e813902760622907c61d0c953b7e19a88849d673b7c0bc8eb29d4f05c40b98ea6a41b0a841008242953b41dc0924a898536421a542ca9d15120ea4542508783f2090a1f6c46707120fb48438424a41703941bb82cca4130a4c0d39090a40f1a1435f520581ca480e0d680c2a40303948ffc1af018547f623b8400a3f70a6413891f783f609921aec1ad053a0dd41ae49579d9a00c477a47ff8ffe1faa4a0d1f712820eac4ab51f7875a0e9c4a5517f8c8245c637187f28cab45c41f345e188ee1b3217dc461081645fc1f542f385e6195417d439b89be0e6c36685e107f947d68688084a3e3093c76051ed854e090237fc0550dfd430e35086728e870b14048827c850b0a1415c87432185479e0d880f9026d477626f91d788ea10021ebc46f07ad42260cb9089025147560d982a306b9418614d82d085ab037c04f42cf85aa02b41674f81868641824d3c549013206420bec6910d2e05f44d3832b064e0ca47c091d70a1a27048ea8ac0a3af0c9c19583250cbe26d45718b5a9f031a4434b817d134e0c94195832706523e0434a86930cbe475c5ab89b51642155c1a190af100620243c787a30f6e1adc2a385490a7a2d545a991ed16b1475e194832706560c6c8ee91d71349477618d832506560c9c1948f8123aa27144de89b10aae0d0c857880710121b8c3db91e7055a0b1c8fb89c69f032d9456591d51395269e0be86970d2247748f8833506663e044d389ed23aa2bc28f8c6910a1a2d3c4d38b44a3c30a741b34f81a3ba05f434b8691066a3e048ea850d13c53e0628691f0934f477418d817d0d2e1a448fa833506663e044d391d783b20df41c0829d06ce02ac0d981b7031606240a985490076027a7c0d1f5066a477418d869302fa475c34b86950d2247544ef85571f020e041bd81bd067247827c0c9cd058e0afc4f4899f048e182c1168f7d1f0247e623c900ea3eb477418d869302fa475c34a867b1682155c8f491f513660cdc55991fb06f60b1c8fc8b4b0faa182c69c51fb93660cdc5598557067242bc40388090dc61edc8fc91e7a3ce0e028fcc2ad058e2d2c8fbc60b0c8147d62ab81d906fa0ce4857880310121e3c3d187b723e947a632f86b6a3bb1a5c34a86910cbe47748f48331065a26cc5a08b1f068214345a28557215e200c404878f0f461edc35b91f58a8e152429e8b3f167a47b45a151e98d2205f48ee8b3923d2143462851e9866a275c34b8bd505b21a54626869323ae19ec32f855723d21af440188090f1e1e8c3db91f50d6d47a634a8c4d0aae19ec333865f0c1217fc35b841f0a8e14f46258c4f09323fdc3d2879d23d21f1a8fac5470a9214f46258c49189e47b624c84b91fee10ec2c951eba3c6155c3c68d399ffe1af2571c5430d6d05f63488d3915c6477408286970d2a197c0be8b41163e2ce41a083311366046435b8b3f0a86476c5a2417d8d2234e457191dd02fa041434b86950cf6197c19a832d13ae2f54626811905b2312c35b84990a7a150c6278c510a9e478c3c68fff0f321b6c35e91e98ba613528eecc5b065a2d3a571cd3902fa041434b86950d221a4c33d831b23ba076408c837d07020ce4156829d06ce02fc286850f080247ac16391ed15c647c48f491f3969e0ccc57851f1968a47be1998ae695c7) (ReplayFast.packedGroup 6 0x185474a481780be018402d8e69052a0a4c74a86cb1d0d204e02d806100ba39440cb80eb00be39a405c80b70dfe0a5414982871d2a3a1c73a86cb06e20d8a408c05b00c236dc03c807510223a3472b85291279185e04c845a884306fc2448813132e1abc3f6878f081611ec245805b11563a14425814b1c9e03ac210805b00be102c737884b103202ec05b806109e2053c4ba858b038a0f840cb898d0c2e1a642fa8293102d1086203847b0902122420281bf0a22259c26484b90842126c4bf4813880e102c23d8481091610140df80bb016e017c02d8017001222ac7428dbd109639bc7458813099225641e784210b12191c49e86cb1cb21f9c744495980b6102c2038e8b098636f435b48178d963a22210c40b00b6052c727884b115610840a781c48843065c28980eb0e42049c72c87150a521df42108e989027016c02f840b1cde212c20280bb016e162c288814b029e393c0e280eb032e254c4098e890d96191a409c05105e20a4c36e881307c2205a4a9c69924c9185e35c805b00be39bc02886dd0e120bc43b28e890c2e1b2c75044218712108249ec0b70026402c0b3493b823a054a49cc5390d6d24de04391290221204e37f84f11025236649a8e7c90af016c742484f80b6393a425c05d00b6394a0e2c05b1cc106fe93481bf24ce22ac0e2926124e613f418c884f127223544258937091224f493292771275213e0df9267115602ec05b84fd0b0a498418c850924e607142029269017202a400b8009109e258442b89711072217493283d313060b4c4c383ab056a3e7a41cc985107249aa427c489090249d44a988d912b6213c932895924ef08b493552758cea4122939c1bf24ce22ac05d80b709fa162a937c6910d65499e934850f24cd49a618d92618d6607147e6525b88720f5282cc59f0b7d3ed624c90589a730b1c1c04995911a252619388fa8d2b1a544284935881610347da48e38d2e0c5c35948ab80c2016c7f5840b1d39216616c822490a70cb446a42258b3e479434682248d2b259411688dc838b02ec05b8695038920e64718985045a215a417c97311be08b442941c58d22162a0dfc1c500c2017c287850909fa20bc18d86b10632052c0a78859037e20e493085f5115618244bc89710d1249ba455c68f00c2017c2fa8609115624fc19688ca915749bc49c832d115520e6030805f11c6237c47888e70d0e17d42c986091a721eba0dfc5d1037e08b447188dd24d2237a417c4fd0a12143c8e88ed9105e496c473482f838a3b648e880b7017613f42c5850f017249d441783651f5e20e449a868d07c249da49ac951068224d241cc93b06822652417c0b7038a02ec27e858b24ea142428786b30cf61a4c9399277105e0f844c289650b261ec41be878f03b2478c41c810b116d20be284850f128625242c987b106fa1e3c0ec91e3105e042c4465277816e02ec2c5805f12f225c44b985930f5e3ffc35e85d71f1d49ce19c927724f20f844bc927312e149e64ca9273130949de4a89273129149d60308fc0a4e719ec938c7fd0d8149be35e87fd8ffa2022936c24b1ced4996030805f0c4617d2458c271059921ce193890490cf22c4433820f042621ca479c53d0d6d0f7e48b832711550cfe19388f2838b1a4435984fd0a12143c348805f06360c649328f8c837f017c02d81bf129a26144b2897311ce126434785930f621ecc3c7879d097213542048e6e837f018402f805d24da25144b8881311be24dc44f868d05b23d247868f8b1dd6164c0e281bf01d60f7c3d986ff0eb60cfc17a526da4d625244a19269a4d2164a935c06100be0f847c5526989321ecc3ce905924cf24d4196888ca4cb21649329261045a496e46b88e311be496c46e526580b6002400a885d04423dcc931c24d1d35498649d832d116d2176030805f24bd2166030805f10ae214c42688510932164c3d887b30f1e1e7481690590756217442c925f8b5217ca92ec98f2355496e24c905924b3164c3cc87aea217017c02e835306111e2629e8190891f123c8858788a4af11dc1fe4f4b9e96093c7a452558c5a16c42f65253872210da928c69d0d9d149e2939000a49f4194120524d873e19ca925c0a9014e0e440258024a4930a3411c412b834604aa213c53b084e45aa390c19d01de05c4390524781b601ba922c3cb00921732921c32d169549061968b32a47f07a42cd523d831a45cc91dc0f3200148e60e89134a46f024422b48b1a46e216410788b0a46f08541088842a46b1fb43de85bea4671a6436652318cfe1aa2917c4a1245b1a8c339522b8cb20baa8e6c1330d4613ec79751358a86166a7bbc69d06a61b42797c4a90a5a0f5c275498f875647224c5c42f08b123be2d485c891d71e0c3e148e98b96172402691cc91cb16ac12f86009177154c28b4885813209f243ec3b50786009242fc08100fe44d242dc85b110a21c242dc85b10bd218e156864090bf21f4438485b90e2216c19388ba90b708b409c885b0d6602cc438885b00360904058869106ce01fc03e8f771e5e0c847c2485b8166006c12087ab244e04e442d88eb10be234c4c7485b8f56020403d807f10c62394895860510b609f413f86030b3a0ab410586090c82264c2e048e591d21eac47286ab0fda1ef4040807b00fe44ac302898b04fe167410585c091cb02cc00d82410f5604e446988ef0102))) (q (q (ReplayFast.packedGroup 6 0x17440b84210136065c78f409b8136122c202806100be017423e8f871e363e843a4824f050e2034386447d8136122c067806100be0aec0e487290dde11f43a48f8a88fb01847d2442188fa202c15d809b081a108440b848b019e00ac0828405017202a40308017001237c407581970e220dc40e48729059a1c3c4d38111096a0f3c7ee42bb8b1e0aea388c421013626242458df101d6205c067802b020a02e4030893706d238bc25a8547022206443858711216e1c4c378916321ce3da2717c4050916026c40b880b081a10844c48df101d624dc1b48105017202a4030801700123f741e789a7059937c6030805d1e3d24de03090bb05e23f52405c0611fd1108640b809b0916033c082840500c2017c02e805b1016054c49b8df11f0e3c6c79d842106d20dc485c8fd2884301740308f1b00be3e1c01580b9016e014471786eb0e1a1c4c14984210fc138be02e80611e36017c7c380cf017202dc05490e71eda0b3413b91fb04ce3b3c7ca808521ca43a47e94df18136103441a850309ee143441888331076265e24c86811c9a1aa24c4c06100be3e2a49bc013016e0592386c19701d6033c01580510dd61bb437887130ef61c3439587dd0222072426484b50b1e15540df8510902f122c05b8061002605bc0b8881702ca3cea40bc48b02de026c206881702f2018449b8ed292ff130c1e749598a76115a49bc09b126e02a4004809d016e004c0b3853b00c2113c71786b6926f02a4004809d016e004c0b3853b080a24f4229481782e205bc03080a9001237c44ac8f37102e027241ac2bb106911f6245810500ba016c0a94421a22a3f4a208c6f90109026e030805b091639f4208814f1cba026c747858f00b6018402e8e51032e03ac09387170e5236dc05b80a901ae07240b7817902e2391472b916f0d6d026e02d806100ba39442458e7d0822053c72e819701d6049c38b87291d1e035c15d81c902de05e404d8e4485771644210409b81ae016c030805d1ca2065c07581270e361b7c812805f1cd202a40288009013624dc73982bb04e6122423e8e75102a0a1c052493781ae016c030805d1ca2065c07581270e2e1ca402f8e69016e004c03b828d0dfe11ec0e4816502e2395a15dc0a90012026c133805f00c2016c734893704e6398c73a824b050e035415d408782f2021a49bc0a9001209d404d40878192021a41cc6a306251de600b80090a7e24da208c4110a06104402d80611b6e400c202801700120f3c4ad44d18cda131a208c05b00c239f40a78e5d080a005c0048e8f0ef2164420886b10a120c644ad83d310ba20e2208c05b00c23a3c73e805d1ca2053c72e87790b2213444c484110746256a3bcc06100b613242458105080a02ec05b8e91037e10842c285111312128c29c8681098e0e8c208c6a90ef21042245c48b12fd256e030805b1d263a2c2038e9a8dcb45c431f448b8dca122c0a589968917122c030895a811309bc0444e4b8fe61aba372c409091601844ad814b1ded122e245814b1dfa1b9402d840b1c9d1b96372899780c23bea4bdc1ef04611b960a5848a8bb3182c2ec44c58dca1aba245c48b098a3bd2245c4050916265a49ec8130d6d122e20288130916018400b800909860f3c2a0853b089a24f47258e871de23efc7de8f310a2a05144bd85911e9d392e02d80170012130c1e788130a7624f422685411d02392c73f8e550a2a05144bd85911cb53a1e20280170012130c1e785490026102c08e8ef29d071a043564e4d8dca12e2717ce35081a38ba4b0c24d22911ffe3ff9056926f15041e7484f8c561b3a409c017001219e433b83d28917204c427805b0916052c741448b909e122c409805b0b32052c6d986b692530c9c4944813909e204c20683a300c224da409c48b109e101400b8009102616640a5850312c23eea409c0611026052c7e048138816204a4cbc017001225868cd83d29027052c7e4448b891606fc4c48997102626141f0867f12e21aa43f6878f12fe1024278896092ff25fc4274961897e2582409c84f12fe06fc2028061002e00240a5895b098a144440983d2926f052c49b4997909e01840a58fc2909f018477d884f08163bf20fac1f703ea1b6a4c6c6a90db61faa245c58f0915260e116886092ff016c0a58e8492eb16a42e54967a4da39ba3bcc7790fe917d646183351075122e245814b08423bf22f8c5f50cce17c24adcfbb08123f0a49bcfbf103310247dc448b9f961086030842109163f0a30ac4c90a21122e210806100ba122c4ad8f1c891710840a580611df6206420281bf0916120421086150a2212d40a7840d016e02a40308013001200ac075895b1eb23f6c0cb84c1098624dc768896702de05c404e8f3d089e14b40b3496780be01847c4802b0172044438787110e521bc40e390e70e920da47b790b71f4524de0bc893692b7206420281bf0a2219e405d80b7127216124acc9591e5605dc75e495982f205c475a48198c2a1084240848b02961324030805f00ba002400a8f8b1e3e3bec0a780eb1eb61f7438a90250df21bc487387491ee23e9410e826704ee1f4c769481788a21ada409c69f10b9204633e86bc8ecb10bc2ff461589121204210805b00c23a44408805f1cd20174728847b091602ec05b80510296053c7268e5d01d6065c40984c90b161ae440b86dd0e120bc43b28e870d96) (ReplayFast.packedGroup 6 0x2d6a944c327191d4a1e196832718a14a161938c58a5070c9c62d5281865a49fe1938c4e99570c9c655527d96860c945ac527b803e400293cc1d906fd33b61968ceca4ef122431f527585b20baa939c32d19fd49b62a49118a4d71a241a086bea4d3073406151958a921fb43c79194a4cf0cac4df52658f2a1f0a930c6990bed48261cf9208a30719f48c19114a49345b43f7c7ef1009491e1de88eea47b0e8c2e452358c160d82917c3a311dd48261c885c8a40b196c25d51eb8fda1aba8dfc5a9229145e63eb863ea2df0c6c359516d8d0a182c35e5165866a288a8b1c33116b1452634985eca2530c6c892c1d306f9445624d88baa1d312e426a84070b2543962568672a087126c8c09043097104d62568135237d42261d59077a3921fb2830c5530ffd1e1606c8784a05f00441105009865a31627f0c1b3039e06327efc2c505013f6e7ed8327065a312a7edcb3f064a2d527e9c597205e1aba7e4c325169d3ef63408ba89f47198c35b4fa1875640b27cfc21b0b991fbe3f790569f2b182c9034f878352030a7c0c33513c53dbe02a90889edb0c541844f698fda415a7aac09b11193d3e14c82d29d433b447504f3d80de054a79dc32719393ce65a5832b138d3cde34886d083d706a40f54f319bfa38fc2c88e3c9e033c04795c3351e370c9c4f14f01968a3bee19589c09def3bc4779c327066a2772778c9bb06562cfa418c831066a2262768c32d066a0c9c4eb4ecf8cfa1a0c59b4ebd968e0cac4e14ea19d423ad6198832513653a864da832b16713a665a8832516753a5e4db832b1675123e069848e9d2b150c91e439b89ca0e6a747c6891f013a3606491648fe3032c3f8474180ee1d02051c0d50145176634285d89d0f015c9044e7f8d0e47aa17dc0d305f51cde14987368dc3034c370493d8d0224f2044c0330111262e29d898a9cfb19e49174e77819a449273ac29d24092686018917884b30a3c12c474d81ae1d322b2c1a70ac91f9601487e48407080c4d04725836a1c92043c031010d185e2a486169ce7038c8304e6b8682414a3f0c0550fc11f4e06387d28a4f06d42934e638076491a72fc2a12011397623c82a50185396e08c84c69caf12142c94e55865a0c9c47a4e5183c244d2726c1f90481390e10985c09be30ca44414a8386a6494232ac21123c9001614d82468007007c00682208003000c00080050ca9268617e8244933707e412249878cde17ca4c2c64522e21aba4b8d07700cd256e23c81bb0d9616224aac1f32491254e024811c927b126426c47a98f4a1ea43dc88090b82194436048ab88161082425c6a10b5217b241ac0e305a5205e7308e491ca645f472744e98d4613a41874815875a0eac541472d80521cb2293c1010a4d204e06d916c901b03342328772901716d40124801978a1eee1938cba82cf19f40b3472d818e2002392c4710a521622390c5b7085a17fa386c70d0e42269410989aa8e43083c10889c28e1b266c4d0821513391ba630586bf100a1d6c3df82f50cb2176a30ac59f23ca182c3dd44938536090a245c07501de067483e43dd8cfe167c91a86aa87b715240c840a382f21c3204dc0a31096026c051805d08163c82117c6630cbe13aa0e5c677200507163c787b10b2d059e37486bc8147122c405809b029e059c4ad83db045e072c02f805b00a207147378e99087a028a0e5c40512b6072c3bc8e4c857745fc35441cb8136122c405816712b60f6c117814f01d60f742648493032e035c15d81270e2e1ca40e54493880a204c02d8e43101a1ada1eec3dd1016053c0b381c487bb122c04d880b02ce256c1ed822f017602dc15d897107c2133c4c283dd0906261c45589530b150f7604d848b1016059c4ad83db045e0aec40a80eb00a2124c6f883dc8927122c04d880b02ce256c1ed822f0576255406b819708c2053c082817b106a07244d3872d0e421e2c31d849287bb035c0cb87250397072c19881c8845f053c075840500be016c028801700120f7403980311d2e39ac72f84670712065c0bc80c9014610e41e784b50a06142408886150e161c4c36a822f0fc1028e018807301d6065c06480a3010d0f76202805b1c8e203449e43db801210144ad801707b60f3c2618e4c87b7256c2268e4c81471bec37c871707ba049c05183db102d3936202893d12b5391610e85cc9c5f035473b4df180be016c73b82871cdd0f7638a83dd0e01185607586ff0ef6132438586148e4b1ca439287170ef60f761ee812692b7059c4ad4989806224de0bc885781923c02390c0b901520b4230ac6150221059e04d8167080a102420589370d6d185625a851082cf122c04d880b02ce102c0a78f5d0136102c24580eb080a1c84261880d10ae1d243ee81bf0c29215e00b8009079e10e401589890e291c8604d840b0a2b10247f14167881610240a78405017602dc00b801310ae14dc2a087790a8616640b384371eaa3f8479c8fdf099e145439049898df2021c76a497f913e0f8445b481d90a220740858842926f204c7184857881638f435b480b9016215a40bc03100e603ac0cb808701921bec37b87170db21dec1178124901b005c004845112fd202e04d840b1f951d260d284cf024d026e030809b1f851c4626186b68137053c04d470d84de0212210cfdd081a3fa204dc09b084111f619882b8884301847ad409b80c2)) (q (ReplayFast.packedGroup 6 0x3f407b830d031206b41b143938be63dfc20b824f1d090e0e9de821b04c201fc8118383004a017c05b885d23421a4c350831d11a90e0e2d593bd04be17f48fd82752046172433b8393270217a4927909f05fa0e3c1c1816f04ce022a9c0c38f070605bc13385f30d261a8418e808b9f8e3f0c7cd8ecd1f96119c065843d08464e0404553bf8a921162947d0010311408e9de8275043617f4130825f0b5618e405f8479204611dc2e483b507260eec9e0928f277e4704288936d8d2e4db29dfc67705ca4efc33953c18a7a14b29dfc21b015e01bc0b7826702fa0c747e18e851f963b3420587e499cf339c62853bd8b5619dc30284730b920e4480593bb91e610da9dcc32710914ede193891e922f245c2ab890a927f0cb449f48d580ba3ec47bf8f1705e2233c46a833d11e12226440832511114ed61938cb2a7670c9c63b53b1867a3e529a3c553268d364e554822d1b254ebe33b8ae2a75b017405b836306114ea6046818c83a30744061808d1d2945fe258852e9f7b45fc35590571f794e969d482b514aa295c9d28a62a7532d949d48166a7570cf452553a996b2157c5ab4d738d56415c340867f1ae54e9e1938ca71936331c9d2c55f02cd4e8e5a58bd116c20cf41b053a1864e33129cfc32714f14e761968a6b864e29aa9cdcb2106862ce29ccc5d50db54e5e1168b1ea4e72e1c2408b74a22f2d8c5e782b514c136169398bd29afb35a435e4d379afa359469b8d871b0a155c3439116a72b0234162827ca7271a7c2f74365815a02ac1b25391871e0ffa9c7c29d06c94e362a68e50a71702bc2c651358ae21b4a0bfc543226a05fc22b5389a0760e029c3c69f0ce6202e2d9880a947b0ccc51e52d58f1e4b52725ce4b0b814e1624c92d08fdf1fbc857521fa43e1faa58ecb1d17a54e0e580833317354e063b386f69c971f04725537f8afe1b32968c68325a14df63118646a6f71e548624d03875a0eac6815379961a0ccc5db52d9842a4b629bbc09507b528ee1098a3a8e4f443c0ca80d70e4d4dd616c868f0f8d4dce0aa818aa5bf2c5c1998bc6948f291c19992de948f291c5655371863648629b7c59f0fc54db618c86b2a6d7194c28c536982aa14629b3c6870d122ca2673c55319cd4d964c98644a4bb122492e5179931e45e29b1c22d0bb54d862388584a6bf008c259535da4ca17129adc48308854d66154924ea6af013410e5355815e162a8c2c68123094d4e06082a526a5261615a8984a6a7459c2c286d2a6a34cec2c9534f8d321b3a9a6c4ab25414b5640192d4a6970ac43205349895619ca8d6d1ad20594d1e1d38481268b4144862534381921be44d053418f4a1e4486252d58d0e155c96a533f863649ba99ec55722d94cee3db87dea6730e8c862533790fa17228c6c14f23194cd61d3902ca6671edc72b5331a5ee45c4918532f8fe61f242ed53278b524c9a996c6090d994bbe0aa92eea657189c32353238d3e4c8a955d2ab26530aa412051b5862a46d2993c3f525554c9616c82f6a6470fd42f94839826620e298ec00f00460f3a861c6770b52430a90ec49b24392bce579931ca6430ac497c46e98d121ba298fc2d90d060bd298ecabb065e2d5298dce6302a54c661fd85f0a62f19f4341867f18814c56242848916cd46ae865854f23554c4e238847325794c46341868116514c3e55e832f16ad4c369868bb50a9e2ea2986c5570aa62e72372c4830dc94c2e5bf854f16f94c26526832f14594c1e14c80df05a14c1623c9014a2af01f48ab5303818202bc168530188f21b3a839c11120e6072297fc54f23563fda97ec1dd06fd4b5e08c92d699cf155c67352fb8abe204297cd17f20ad4bde305863ea5eb17cc2f7847707f54bce1e285c8a5e3408410e451d82aa1472977c1bd03152c261998b08a5db0ccc58752978aa64a5a975c341215d4ba610a821314794b9e35085b50ce54b9610a8213148935a62af85531ad1396e2a38e5aa5c712042c94a3b842a28ea970c55f1acd4b7e1088a62a5bb1a7c33952db841e2a9296cc21114b14aee29c84a31c8b013402484c6935326a47224a33842a084c5194e459c8a4aea4d4c32d066a26a24d5c335135541762a4905ca5af07640c852d5a5661af2969c04d07a54b4616c898ca59f0eb48e44b1d86662c72966cb59065e2afa57bd2cd065a0ccc57b52cd95960cbc5b252cb8cbe19842f652b1a5621f0a523c213148d4b2600790b4a2df1a4c8b752c78aae1af2962c33713854b0e3e287eaa583167c33f9006a34f19fc59850e98b9e172c1e491a6a1b7436c327479f8f6e1e7c3ca86870932155c87452bf865a270a95ec6910d9926a619989a8a577269419789b4a49b0e74926439f804600441cf4e4586623912579c32d06662bca4d5c33313554ae629b91189c8b0cdc55a439f873e0e4472252b7808a027295ac32d13814ace3048646a5631e5425f4f69a3923da2957c6090c914ab61d6902ca5571a7c2f64d61893612646b052a991360c9c48352a7a5464a9619a832710554a8e411832b11054a8634d8672a53f1a7c2fb529d9d2e0cd4870529b865626da94cc55f0a2d4a5e2ab8d609d334a5c74c51998a8a0f1c8cc5297865a0c9c623529581362542642c32719094a4e1938c56a523078474a51ab8f4646aa804c32720114a3e0ed8e94a51b4654357528b864a2d225adcb45064a) (q (ReplayFast.packedGroup 6 0x1ca443086ef045a44e6a108e6c90370b6424c881b06d2018402f805d00b601443c791e302160434084883b03b221841168f891cda3c2c7a383e302461f8c06781c70b4e44e24ccc8fb129e50f44bb896909320f7c4cc94370a22018402d943f10061e3ca1484b8a87f19ec030805f00ba1b0435e83390c1217c47b686a4a87b23ec1ef81bf0d2250ee287809b2871253e47d83df0136253c0df86910a0a50e64a2855712a1253e04d8507129d50de4cc855712ed23ee47d84fb1ea923ee04d832709f623eaa1ac69b00c20174a19c4a90aee13aaa18c6e310c545c68b886aaa85f018402f8f7b099e3df29f1c05f00ba19bc333830e9e23018402f805d1e220c242eb93e2a4234844354542da0ae47143f644d189a21732a15c6ef00cd50a61d1841ca84f0f0447746158bd6468a051c6850c2900c601880a2a77f02649df5425865a3ad2044c0cb0111268606489a0a2ff14f48bf46dd80aa1b72a11c19727ad5086206802f00cd507e16282bf0185504e29b9412a83b1ef42e246378d3218dc367541b893a055c28c46278ae6166a0efc62703bd506614f9200a82f0d5c1aa80c2a82b07a41bf54138ad6166aa08c1c30b29503e2a990529fbf02347ef540d8c02397c2fb540b80f6020422c53a5a3824e92a04c6690cd6040aa03c0db013d50162d683bb0b914f3e29e93cea187430c2e7471f8e3e1bb28b9c1e122e5500e24d84bca80306ec1b153cfa78214cc8b581b501854ed635085f29ad3151c8cd4d658b5e08642e54cff9ad235949da4c45988a33fa934c1ad03110e7e631832716d9022e9e7839f124216ac934808b27ff47ec32553fd864a0d0458f53498d464d229fdc21b12414d069a09114a7f318849f3864aa7ef0c9455953f5864e32029f9c61b0c01439634f90e4809f045c027527ba4f609929edc08127b54fc68e0922ca7df0c9c62653ed814e02cc16653eb86762cda9f4c5f12726407a8bfc16122fd48b6254922ca6334e4c98c510da21a14c29f0c0c127c14f9e14c829f0c014f962d589750c3647ec30053cfa79e466a9f1c33906c14e762d585cb27ba4e7283cc0bd20f14f3e2a48547279e24829f0c0af05990e7e33b9155073d39de01a8e76873f19dc35b81d9231e0e7a9e7c5ab11d24f3a444c1b320010e7e2a48921073e045c10e80230b5e0f3c2e4439f8a7a1524490888903123cd480081b306fe47ec1cf4f35803e3cd29efc67d20ae1fac7ff92af0d7d4f7602685c8a7b70e44012528586664a12851c32921454f665d9832719514f5e0758126873f16ac30086050c3e0e7c21b53d5858e0a029e9c32915814ed69da8bbc873b0e7421b40f781ee0cb47e453d18b5649a29e5d3cb06394e2e055938a86170c2c9e5c1410625468633b88f283570cb45a2415d82ba062c0d5810291134f2c02291a1111208742d785c8988b332419d8c44a79f16ac8d9860503f64e8a9e6c435236546868d093cb9112173a9e4c15f0a5d489633e922520ad2fe635091c10ce50e0e1c18bf8a78f32cc2ab8c9ca78b0ca453c53c396aa0c9c62553bd97224eb61938c8689c30c3c07e867289b7136c270902091132224023864f01be027c9d3c54923354e9635190e4a74718143108264a73b16ac30290dd0b95470617091c08173017c05c93aca7032b841938abaa50b0c9c573528389524f02934d3bd0c01470617180249f3b3e74744824f1f09468e1548242911322248d0c2770c9d316632984b897f331641a18bf8a22f12042cb4d658aae3592861c3cf0b5a172a444c0470132222282fc4b9218a12646af41cd82be07340c548898cee172c2d69155079d0cfe444832d067d408e7428f9b049e3dfa7f8c6a3095a0b8c3394a6b94d60c941968a4a94d729ac526408b81164ef42d58d730b953ef66368d85864e2dda6bec191031e07348004d73a3f6193a69bc54d02cd339e9448b9899271a8c82f417f82fe324246accc9064e2f4a42ec0991d4d205e8e085108fef120c7f8408b8b56022c2e5473f85ca427a000c059000117a62f4832d064a2d322f4d28516c50e4e625834317dd0e0e1a0833d17d105fe1938b9a826b14f40af8532825712e48628499192503de9418b6481eb03d407b867281170e0c04593bd025609d42d586b1022605fc080813482ff044c33b867301fe04d60a7818882570e0c01093bd04ea47ec10d85fd04c2097c03f86090b56099c045831d05c604bc089812b017e18b423c84772342090c09a83130cd219ec9e08103072617242f383cf02fe14422f3c547029e06421c9c20b02de0e4c2f38405063a0bb439f850b029e17a440b87e51d89179e9ce8a610bce3ef49d1473f80c6142c2f482570e721cfc7ff87f71ae636146be8d368bd3179c19385e927420ad494245e99ae64e9c3f582b51ffe316c67386bc8bcf445c9d293a28257044c17180130c72430c080885c81174ef413a91fb0bfa05bc133812b08ee022a1c9c549234504ae9de827523f617f412f816f04ce18e409585e70117022c7e3412b84ce16ac9de825f04c217f48fd8275070618e41c980e9004205bc33b85e906be09047668f9b25ea3ec47bf80cb099212b433980f501f6255c78b808505e245ec095485d8312075e0eb9268872705bc4778fc71f360e4c2f3808b9f860e2404543939d9a05bc2f482410be60e4c20b872d1d0917a617190c30202) (ReplayFast.packedGroup 6 0x3f047be83390c12253c18485f111cd02e605d80b70b1602e442983df1d061fac7ff893f05b7017c2ab82db215d0b7e16f81bf071b24a446142df87be50eca1b42db90363df2114c4cb113d067e0cf833e83ef03ac24f84d68343107c2ff419f8ee202ec47d80b7033e162c16d82df07be1e6c35383690cf6068428884050d4a175435687eb1ffe50fc35687f50f6e1fac3cc87ed0f461e3c028897912da260443291e3093240a47fb90cb0b26043496884d709aa035c0cb838908ce05541c681f70452122a352c1a10cf60c543b083390ffe25e483184d88bab23c446e871911bd06862ea8507017602dc2c583df0d4e19ec02f805d00b64a5404d86ad02ce1ffc4a387ed0fd61fd414b8339093a46143d187990f6e1d840d08ff709ae13542c986a511ae174417886e11cd91dc60cf881d0ee2141c94a477191f6067c16d879b0d4e1dc4352816700be018430485f08ee320743b880b700ba016c009831502ca076408c8152903b1dc447d80b7033e0b6c16f83df0f36017402d80130aaa207418a8761067205940ec8153064e041448591db1209207640e88dd0ffe0d0c482481d8e32237c3ff834312151c6635386a50ba20da433d86ad07d312643f687eb0fea1e3c7ff87990f6e1e7c8f1902d20b6204426a85930b2a042c1c2819908d6035c0e3871907d11dc647d80bb016e067c2c586690a5e14f434a82de8ec3017c02e8f6c833f067c16f88fb016e02ec2c286950dab197c479419f8f360f7c16f88fb05b6197c0cf88f30d2b0c9c19a88288ab3055c865419f8cf61a6434e86ad0fea1edc3f58369033e0ce436385930b2a035c3b0809b0eae0b6417a82f7276e08b41a5819700d61bc43958335038d0d2e030805b1d22175c74f419f816e004c800805d033e19ec34c869d0d5a1fd43db87ed0f1e0da41a585930b2a035c04d84cb064e247c4678849120a08b48f1810d071b017c02d8e6d1e5a019c0b890d68697026c283894885b70b7c1ef879b11f60b6c1a5838d0d324edc33d869d0d5a1fb426781a50a9a1a542ac86d510e5156619385588d2b1e3c8f186950ec30c9c4674695896a026c1b48695277208b47344695820a017402d942f02a608b40ec881c871b1a7434c867b11be0b6435687ed0fe61fac3c787c90eae17544ae809b11be25cc0d2854d105e0bd419c86d30c12177c2ed84690cae0e3425d83e7204e4f5a2eac09b0a0e25122acc90b0a9e2442265c32712150d2e16f88fb0696132c4bc434b87be155c2aa82de85b70b7c1ef82db0696155c2aac3271261136602e805b12da478c082810b02a6076441f434b91f61e6c16f82db0696237c350897312f20c5402f805d1e223c1a265c327122d0d2e4bc82d91d760d0c48b42db85be1e6c47d867b0d321a7416d88df05b220bc91082f885b71a7434c86b905be0f7c3cd867b0ab2153c2aa82db11ce25f416c8e831d761fac3ab82f90696126436a896486970da414987990136136436d838d07d21dc43b0832706950b6e3cd82df0cf6132c35687eb0eae1e6426c82db05b20be42ea92d085b719ec35687eb0f32136416d86950cf64e6234ac05f00ba3c3216dc69d05b6233a265c3df0a9e1a7434c806100be017424c84cb1e12215436a869490ab018402e805f1e121a74470822d10a91b5632f893885bf23ec44f82df12d21e6c2a6867b0d5a1fcc3f587c90eae1b544c8869d10f21a6445b867b05f20bcc32c83390da618242ed46d58cf61a6445b869d10f2153426789830d5a1fac3ab87f30f921b5419c8881111b0b7417a46d58da618242ef42df8f3623ec44f867b05be3d5474185070fd622643cc83e38932135216fc8fb0f3625a44c8869d10f21a6445b889f0cf6017c02d86ad0fd61d5c3cc83e309ae0b7c73686c50d9239c473385d305de1b6a1f1c65b099a0be216fc67b0f360f7c47d889f12d21a6445b869d10f225fc44686ad0fd61e641f1880f00a2135c090850711321fb43f587f50f1e1edc8168595005e033c03386eb0daa0b7c2d386da93231a7443c8699116e260e116884292d31e6c1ef88fb113e02ec05b858b1196155c4b4805f00c23e2402e8f1d0ffe3f04178831510f125a61ef88fb113e232c2ab80bb016e162c3cd805f1f1e19ec4a788b70d4221e4476849912d222624bbc60902cd25a62838f54929f175c0b348ed8ffe0bc441dd21f1d05206e02e82f11e291e6e47d83df0f36230c44f81bf0d22155c465479b91f602ec05b894f287a25dc4cc89830f36161436286c910361a644c8869d11da0b644b4867b1dce19ec32f805f02963bb408588f310753bb624c8eed23c53b9e4b4849900be004c0048ee72432478c08e8eed8f1a3bb42e986da930723ec4a7943d13321a744768699132225dc4b4836900c2017c02e89831e12144409184051cd23dea773c05d00b60414085815303b220ea734c06100b6017c734814b029e3b9c7a2810b021a218606781c72142019a3cdd43d11f625dc3cd899900be01742678f0d10371a644c8869d130623b23cdc8fb129e50f44bb83df13321444202869d11da25a424c867b0d32264440d879b09ae048c26a87b105b2164c2ca80d7037a50a43c68861273219ec02f8ee902961b6c1be85d30d8e3e42430c36900be016c085810d038e1ca443086ef045a019c736542981ae12641b4805f00b612e48f1810b038e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfa277c50109de162a26dc951124241a41e7821d273a136c217938a92a30f341e98391202e25642c4447b80160074869911f07a5097614982f104ba25840268f70860719d405d84c10605097606981931faa3d6c077807505260bc412e90cf0dba3b4c38b847b02e625fa12ecfd50156251c85b8f7120f209cc7cb824d04b9251e8c986b708a2027a4a2c1511f85250e0718941808201ba3bcc50d09fa160a34bc6470c3e193c05b85010ada1c0c80e80df0d2e092621785f904911a5e80b939d0799092647483cc840724840dfd1fb225502ee544892101760924007802307a502ee33a86970d66090c101800f225902de04d8945037e13d405d80b71df244643bc85370a7e150489f858d128625047f24945837e13d477c9295013625444a2855f128d4a5695c81bf9df2067c0df854d07be018402e809b12a250e42a984eb0952251a90fc4a125b9484e05980a700f601fc169827ca3b712142cb51b78a8a0f14a05519f8a9a3dda75bc5451d6d45e6917902ca2e313ec201510d816a02c4040807d2219456614786dca27348a410e45ed8cd619bc2f65121a26e180a88fc0b501623b5c28084ef0b09261e3358986a237020403f86049d231a642d88e90a2030f5420e4535895214d2870c02300420b92758c5a91d61214e01084af1e32214c29650d783b204644d350d380fe02048954f9f87963e7a850c5af043246da839c57721dd3d1e33b8f46a04f36f48138e3ca0cb43443e94fc19f822e6278ec40b081a3c7281fc4290bfd3c7678e8e36a04f102c71b4fc1875a2e227c8c20127253e2600d807f001601ec76d87aa9ef7034c0688e1c9ef311c423c85fe9edb0c747154f6994b22edc1088ac09ec3013489083d29eb34ba496d8b0c9eab159c44448eb889623ac2e24f4784ee087a7a2c677007e08840fd821f1cc6404413e4f2d863e1462793c2e925813c76719804d19813c460f78233850e08ca227c44f07a933a65cf832d19d13c2e2bf9152998319dc33c90d297971d846c74a29832228a23b1c6b522011c6e5e5832719810d3638d82f10ec60d32784c5b10c013c1e34693629df318743234eed907e00143244ee99efe3c5c1788fb09dcf16c431586009d77107c8ba4eb98cf24552758c2010bed3a7e8e4919e9d2318ac2f64e71801e446a736c023048139a63158a829ccf120c3224e65a74a009267dc47928312ff631592bc97eb4d942e24ad58d361604368499986861a0c446921320ad264e1d38f6892cf11e42389174911b08b444648e191c2259c73248e191c2093c1268f6091c33d7c1288f7891af235c12888e0927319e449c49918aa620424c1c6810a9e40c24c0c0eb032e41ca4bfc729039125f601d940692db40b424c903e929b16c49f9494b92da252c4a649798a8e131a4bbc60b0d0a40ca4b9c61b22e925c635a818a92db05e44a6496999f631541a18bf492cb031c03449639ece3e6c1258f7e8f43154c7ff87a126d61af24aed4170da1253e1d485be929b3ae40b88eb0929705dc7934949955a298410a8a44927f083c1088bc4926345c4322491f923e2cbc1078ad4923f084c1088ab091af00b446b4917805a019a181c24704860c0c8324911805200cc73248fba1c226da478c53f22b1098e31782630c0123b6238925291cf065c4304395872a0f42470c74b0571235e1288064919700a403348b78d022daa432c6830d022ff242ac32715d9214e0da8164860f0c1c18083788e7f008c010873e854300fc2e4822084030804150824090a311bc1cb84028fb7182c7ca82b50fb511b623684650b25213602a805705f1206e17c881b00aa447a424c42f1e3114be29b856b0a5d183e307855b0d7920fe1548246905f153c2ca482988be124240ec23d043916ce2d983f70be5206e17a82f90346049a407c53d22311e6e34d86cd0aee1dd623884368ee318fc4c985be8ec332b41a18c308e3f16c42f7471983a60d441bc46ef886a14b2370c31503b20de2352c04d27b517562bb92828aab175c7e144d98f7a1e3c2e282e90979135601580ed02e2033c0ad871f00cd119e233838907cd081e13282070bfd132e043917b0fc10fa62d5860086970c5488542df891245e216dc78f0ee902e6068806880a30f7c05d80b70b160b7c11480b911963a0c3f58fff215e155c0b382971eaa203c3fa87b70f321fb43c7868100be016c0288507113212648f1902d2052164c26b84d503ee065c06b846121221b7437788ed227102e61f4819f05be08a405c83df0696132c74187eb1ffe026c353806100be155c85781670672182416d8369067a4f2c33785f7123d0d2e1f482df045202e405d80b70b160f7c0a5814f09b2155c4bb834a89b302e4265c8f1062a24fa1a5c09b00be017402d855702ce0d2c7858f471cda127c774434b80c201742eb834b1eb23c7477c849f819e1f84015897087d3067c16f822907be3a0c3f58fff01361a0405d80b70b16018402e82d90aaa155c85792eb02ce182416d83e905e2175c78e43e980c2017c02e8f891e16174c26686da85b7155c340806100be0fa416d884d129a17dc2d4859d2212252a16dc06100be141c42889650bee16a42ce910912c502e61ef8e830fd63ffc3f6878f013602ec05b858b0172127c16d89510a0e136224fc3df017602dc2c585551d061fac7ff806100be01742ab90af02ce) (ReplayFast.packedGroup 6 0x1be44a991611bc103c60178df51bf642dc2068dc5013b02748b040e98cee0b24381876f00f644f204ed42b0df5006604e814b0c4a00640698e26803302740788de70c4a19dc0018e0101f2004c00c8703028a37dc22e80e90042003433a86790c76389c4fd83d31c46245c20686eb0dea1c4c3c587dd092a13242c7851081f302fc04e80f101e637bc33b80031c02189400f82c101f206ec714862500260064160801f013a03c433b80031c0203cc6f780f91cea37dc0678de7033a03a401089170dd61bc438981250e92049c0b98e250992373c2018273129904960ce90250e461cac093914d02b503e66f3865f0cca0c3471082411c2209340f78736813b18940318677000603a433286750cc60b1c07c8193025a040c0d48153063a0bb404e8ddb1bca37d40158125019e124681286f10d2e019a04ec625005a007c07c86650cc604b408181b30cbe0b1c33a862500c606a40a9831d06260bb40da819301d21ad433c897f0b36057440b8405013a019c54e8de882bb1854323409d81f21994331812d020618940d481b50d6a0574164863b080a027207cc6250cee000c00f82c1092204bc09d814101f209046fb89711bde38046ee8e1102e20934174899c892303a433b80030c4a004c00c870312fe1174010800d0cf218ec4a38e0b1bb6379401589f7080a27e40338e070dd61bd4389878b0e921244706843908e20f54704843b1c0927de22e86770cbe19d433c866307a6381420694210dea1e2c24884950876163c704851108e211bc27549478cc6189400980190e0625fc22e865f0cea19e4164863b005a27dc4fd8697128e191c03384770dea13ac3c590f70a2127ee312802d08ba018c010800d0cee19e431d840513f2019c37a878b092210e488049f78c4a03a400980190e0625fc1648de913ee1bac38989f91c6a1d244a38e3a93f311dc32349f78c4a245e34b891692ff034c0678dfb029e389a312c2c9001a36f403780130032198432f82c10c8e25fc31280c313ee10642f949f7803e42d4096865f0cca198c0a88149061a06cc081497f858e0b046de801f0cbe199412188b1025e054418749518cea0c746d9409d8cee000c04e802d12a1027606980670dea1e2c71f84630042003433b86790e9a124421c809d07aa37142208df8928f004c00c86650cc640740dc81b502051af632386770cf20f3435e83d30722251a4a8c02b1bb5251e33086b508ae09cc30246bd8cf219dc1e686b5009a025c35e4945a41a2a2413f46978d2e38f2458c6751ed9203e01180111db51a5e34b840d0fcf36f43bcc1511c551a5e20286971cc6409c39cce330e3f011c66046978c8e101435a86770cf238cc1e686970d7b115c2fe827e8d2f1ad433b8679079a013422b839107a5166634985898c361c7a280cf671efe093474244ef800a08044a644db9d8a47c472444d39e963982266c4b91ffe194c35e44cb82a2238223dc33d06822f8218cc589221a030a184ceef1c9e093c775430381fe059211bcc1d19220cec6724159949a28cc53f40bb86620c944ec406580ca166488c406582b244fc03286470c36187c304854d1df213f42c58583037640d449c8ef906064db405d86850d7a200c3c783091a16344c11b902c86131a1435e88030f1e0c248948ccf199633449568ccc86131a1435e88090f6e200ca0883088177343405d8d05075a34a2184c6850d7a2014184880f13f50c262cf83190612203c4fb430989320c2218cc80f13f10c263c784b9075a34045fd937516cd0c0e6878d2f1a2e3424695825d89320eb42cf84b90f261f042df424999a60cb45b942379a0634820fad1d921890566323861f21b6193c77c87790a1a142427e858b015606ec12491190a7644a41e68921116244aa05dcd231a2a34bc686849925aa12e205bc31906110196327825d1286056405b86470c36477405d80650816394a05bc64704ba11ec30f90db016e3be40dc84e30a02030a0acc0b70c8e187c86d864f0c36477405d825d08f64804032840b1cc23be433a81591d12406c0dd82c90596037c1b284ef1c920bb426d804d0096248472783cd0872132a0acc6470c36477405d80650816097432790db02b20bc473783031d090566323861b23ba02ec032840b1d0a193c323861b23ba02ec05b861f21b6097423d920100ca102c730819701ae118402c82ad1df219d41818e6f0526056472c81b509de030c38180df1c92136c039804b2122393c38b87e082b30a4c02c80750fce42441f084cd09a61cd411b823903de07d439c825680cb02dc323861f21b6193c30d825d08f6480433a8e9b1eba033c7e58065203a406c0c981b9036a3f5c7908f410d2e420c81286f102b23b540238947216e3dcc87383031f19056607780cf005205cc0ac808504ce43b485d469785da0bc47768f8c82b303bc37d86f70dfa1c5c38e872b210643ac0ac40658c9e191c30d8fcb016e187c86d825d08f648047ae80cf1df219d405582c901be13bc1818ed509b63e34014804d009624847b98efd079a09340bc843922860192280d38b0d2e162a12ec6470c36477405d825d08423f8c2048e9a8843102c2038e8a84bb191c30d91dd017605447e584071f7502ee323861b0c3e436c32780b71df219d47f489451d261084069847b2402143428484fd0176162c7c581b9037606d478f8fd504ba)) (q (ReplayFast.packedGroup 6 0x1fcc37187770fda1dfc2838e5b0746319448c83df0d32199c04583cb19624f6c24182630c8a104c22280c303ae0ab4031808301cd1c764a589f70246151c0ad81190cd20c8c82b87eb1ffe1fb43bf85071cb60e8c63286990cce059c735860918a207640c88083008e254c63b871d011646cc658841f0906111238ec3d10e1710d42ff4323a0ae1fac7ff87ed0f46328424e855f1cd631440ec93690315056e4fb894b0686056c3ff855f064e2eaa0adc9f712960d0c3ff81230a9a19a42a3852d129627dc1a182dd0cf6415c1b087eb0c121d5c17a82270a0e199c9f44123a77a252c0ad81230646199c91e942c864732b41938bb682b71a7c6098c948247048c3f6867b0d59048e4fb894b02de19ec3af878f13f64ef45f282dd0686310424c9057244a1ffc1b087e30fd6048c090855f0b461d5c17a8295064e478ca1683b1021e1c2c852871d04b6056c1914c4197ca304e34f8bfb864e2e7a5f2c69f13f64ef464a878f17ca2b9c3c792ad0f46252c24c8ca118ee157c86285170746107c9df4be58d3e3254956895318ed27ee199896893ef1a844bf86a113ee30c44a590570fda1e8c3c7869f18423ae460992ad13f6301a56dc3a30c2d27ee3508c1312a627ec99c8c2a93f71a8434f8c21182612644a989fb277d2a26784827b0c12218a4fbceb913ee1a845ff869f1296415c3f6878f1842197c60993352016301a53fc113134d27de4a590570fda1e3c350869f1842199c9238c0713ee46a460949fb9856107c94c49f7893212e41d183ad0b9230c24bfcad306522f824a9c69f0d3219a442491af02be254a4b4c3291689254e4b3858a92971a645df8699064e32d24a3c1bb0b1525162178604922f0aac901482981be011404f900b2131203e0d992688fc318e423986048fbb10a48ba478b815a09023c2c38f07f51256017840d09291af614c86bc8ecf0804835827e8e5f1d9c2114217849a07bc0168495042e1cbc379476f8d8e17ec339474d8d9a199c2ff47378d4208f42f74731849e02e238ac4df07f51c4e20391328deb06d436843eb899e0faa35ec27105a11a5e23b8402836f06dc09b40fd80be0c14339909f01fa3fe4259461588be1852312c63d0f0918561c3842289ab016c07180c2846308c4398806a892b034c0344491a59201ba231c08d0321113e0ef864a8707288c1958cbc862701dc194832f16710c364a58ea2852325a4661833b1881096661e8cf7067632f2102c20517e60d0c629420586820cf45f141f192d20d0419e8be483d7139426e867282bb0e0c622411d9ff630f2078cbf106863142077c32715bd03a629e93c880ef0cb4199832715b5019e2a484528077008c10285cb07a900660338019007636a40a780671b6600ee0a88019029a37da00cc2c700320bb4033877912a100660de8067058e099c01d805f03d61de44a88db91b4a035c0cb801902a6368c17f917d01d61f846da8da10e2a09cc13b90951b5e36ac0f880f104b211742318da701d206d46dd4019858e019c3bc81eb1b4a36e44a8803b00be006432f866505920b040a5830d01de04744a2824300ee008c22e917107f9047611e815c81df197c33281eb058e019c3bc895102960c346d28db90076017c00c82c91b6e118403b8313007501de0cb80d70cf201ec139811d030236bc0b78da700ee03bc84186dd0e2e0a443948dbf0392406c2c88dba83d7019c09f81ea86272514187c61b0c8d04b623b812c841319dc882412d8c2a17ac01184028077019c01d8dad02a2384201dc067007604b40f5c1411b6504b609f803b8076019c133812d03d636946d0917d0296368a0f5c03b02a204b6033865f0cca0b1c133830f12a2373c6f3917d0292377201dc1bd00ce197c33282c7025a00ec18781eb12a100ee332866104ee09cc104865f0cea0b1c18e83130c8e019c030801908ee03a40d98dbd00c201ec35a803b1cc6051c20b802512e20e5c229881283d71064731412d84e6019c16381eb1b7a38646f58e3d1c6e051c03b828d032e035c230812d1bc507ae32f8665061e22c2096c0eb0db9019e0968dfd1c5605046f58e2b0296378c0678067058e19d4715831d05da00b424887e0825b053c71540f180ee4562033c69700ce03c46ec4127809a0f52033ce3d01e2019c138880f04ce049c096819d888238ca096c0d32435049e06986770cf20134093409d818e486a033ce0b01e2371c0148697018e0b1c03386f50f16099c3f2816f243610e404e86770cf20b2431d843d088238247028391025a0f54703804b08c2376c24a81770b1e07ac6f6412d882a1af208ec043023903e602386770cf203e204ec2c1058e027406780c71bea42dc6e2409d8d2e0272093d25b2435027604e80190cf2099c0788127025a37e46e887e502de05e44a98dde825b19dc026822103f207b433c8271101e0f5421c801904ce04b44a9921b1b9637246e0828d0056019c37590a504b504b6133816f0fca3762093c6791bea38146e387e502de05e46ed81258096047207cc391089d027604e80f184ee383a04ec267058e0b04078802f0746006435a86790c76116c04e8dd51b8e1034138880f00ce1bd43c5874d1bae464423c80f91ba610dc28985291b8606340ca84d512a6370207cc43b1051027600c82670d2e00bc07c809d1c1503e6017867900ce1f94376816f02f2) (ReplayFast.packedGroup 6 0x2b484391310542016c104878b014e1a842f180fd228641fc7a8803f043a099c1768e631e2e45f4766514382923bd207ec305026644cc07e513183f200fc89b878b00de02b4898908698531a0461451419ff2131a89ec34318ad39969a48e64a26f07e420d803f227e0882899c673095f12c42578024854300fc11085a9054144c60fc884b044144b624286430c124af42a68e56a25316ac82a8db48ee31e3c3b85127808a08826c5c32b064e27226b6cd8b1ada155c6ce512383e60a3412d4ea98b7209843004e5d80d225940158ea89a6712c40814c3380fe3972610cd051a660eac6a04bff97fe30cc1f08c20a23f2efc2af8b9ea2334b846c74d178aa6153c68b4f05833606947824f0d80aa015c786478b8f1601ba854c335066642a2889c1130311443602083d4a1fb199c30050f79f9e15547bf50ed85460aac30049ad93d60ca44d6462588ca1892875c6cf19f61b4285dd0bb031142f60c481910a7a222285dc78902d9414e8298d6510f90b6e81682db081d42de2399252a167167c4a750ab8d3a15ac36850a5885e45d284cc69b071e17841fe5095890a1912848c3bd227d420e0d68ad4a0ff038438245cd8746082c2e6507788e610da829d0530b9141563179174a0a7465c10d85cea09f359499b501d963e27340858bda9fab2d3c4f6810b19213f4e81581249f67031c8914fada7d62d3a13cc2d304f1138e2718b469f2f182c6224f8f9f5a3e6431e8fb29eeb48344704f73976e270c0e18b5c89c70c945ae425989c645a48e74205840a09627b8cf39064e0cd44f445e18afe17827b6c33506562d020b5c16b0a653d561a190ae9e970d0c8294f4197420c9c64b4f0b9e163cfe5a0832b13793c2e19a832713bd3c1e1938c7e98531a0c33e8c289b0f33fc6c343eb88d20faa777c687258d214e33c921e885710ac4294d1f817a347a30ac43b0c29333e3308cce8e2711843894eeb84e64c1a248c0e309210c4e13383129db701ec87e48cb818e232a769c2c704f5259601489648b671a7c2d94719862a1c62762c541247d06c634d8f0a82db06c40b644e185c61382245c0550915179e08c85e69a3f0d549a941cd8a7a073268cc2e125cd34466888d1f0aae3462751d01f08ad104e29484129d3f012482a482984ee20a2737c1d306f1236646c8fbe999f199c3378cce9cd70ef42294e59854e091a727c3ad1d3d019e28b841f00cd38ee1b78fd29c6b41dc3574e118dc63112704c55724e1381e2a3904e9c0b0dfc6fdc2ad057537e61a19234911b1a3444646238c462a0a6f7d0b31d0537a62bd91529bcf154c9384de18d2646fc92f8975055239320fbc11f09d505d68658175105d043e24c86810d5a40a43f687eb0fea1e3c3cc87b723c640b426b81f70b2600e40cb810f01ae1c3c8894ddf8cb20bd26eec49b2096146408293729baf167c7834dd38a82166a6e8c35924a1373e0cd81990ffd372e8af85309b8b370c061857d12b9370e2bd91409b834f3c21980c31b7f15e40744dbb8c5645d207dc0fb05c936e62d5808b1b6f0ef42e44db58c0a17fc15286389b5f182c14c4dad8b524b721ccd0e1073136a615a8f9a950b2a143684aef864e2bba6d3c5771b4712a48d74d218fb21efc78347558eaa0baa223c4870196111a4adc33d215d163610f90e3044113a627e831c86c711e415586cb12b606ec0c68d210b1a0d8c03e9389062a0d9a1b1c6cb08f20d8c274850b128d13a66d186650b1a0aac0dd86cb12b60634690819100fa11e46d38725226e44bc83f8371283e397c6494363a24e368c330865f0cca16341b1895b1a42064415586cb031a01f423c8da91b4e1c9489b912f20fe06ec1b8941f1cbe13a49da4da9a24e01f436581bb055611e49c58529226e0d9c18a8381283e397c81b802325e9369e0798f5494ef0c9c53b4da5864e29d2522d3c51489368e4ad86b69b434e845e74d9798d634ae1938b748b1b256c0c6858d1a4134a624c86812421163636581bb0b1a34a4855458d8d9606ec23c8d2909ee1632694c06100be005436581bb055614a41b3831507024f8c9da9127058e4e8a690c2ab0d9650020e4c1970391256e29e854312b50d8e36581bb0556406c03e8363031a3bfc29e90aa9a2b19bc17182e1266d343ea0b8ad503bd342e34c85711a1318d43664a8f877a173a542c37d06f633ec367416b82ca05ac0da852c902b20545428a8e9a030e641fd4ce596e22a1e5b383ad16d12a165428815074e2a1a40ac8151509334e30e8a8280870634021818a99a30124022818e999f0e641ff4cc399fe365a2b6c56d01d133060118265054a1c82655c5b912893116242863e98831ef43a7922b0b81304e6098f431eea16447b94c13982631041268f490b223e3a620ce610b223a72609d2631f192fee5d68a57157e19545d74be58c3a1b3a4fdc6ab217a0952310c621226127de1d685be92a732ac5da494b9f623e4c1908f328ee3194c25d475f87ea497a38ec35322891116040847123fd104e0da9360872b468c3004323858e0dea14cc59f0ee1098e8d983950bfd056e30483e882471a7c0918bfb1929048e0ad81230a8e27dc4a5866902320c8c38e854d22fe14b407486690246141c72d8391023224642a383df12a610cc13183d1008e4aec5a2833315ce0644140827f0532075a131cc77083e252c334812320ae))) (q (q (ReplayFast.packedGroup 6 0x4c14367434b9d720d2a701c35503a137a62178dba9bbb02646be4dc581be0b4a6e0d0e11a01077e2b98d85282a077a6c2c2cb1b092a3e0d88a8e9b0b233c0ef9134801300247ac4d2d80124502619c009186534ae0048f869a3b002489944af801212ba68ac0091cc9343e0048e9e99f700248754c6d8012414a635c009209d311e0048dc097f300246e24a8580122a125bbc0091a291116004844496a3002491c480b8012202a56ec009270d2a76004903c8c4300243104a8f8012343a352c0090d49245e0048916889f002422749fd80122fe24f7c009232d0c6600483188ec700243b1495d801225724cac009283d25be004941683bf00240ef4961801233ea0ebc00903ad24ee00493da925300249f8490b801247020e8c00903a1241600490e890fb002443e48df801239d2381c0090e05037600480dc919f002481d40c38012030a012c0090049230e0048ff8916f00247fe48658b6e4d32418c54f1bdd02ee05d89ef066a2d421c6cb73066a27f21a5c34b10860e3234ad01f0bed0d2e74c86950696002429e861d1d661adc32f8de917ca505c165864a8d2b20c499f869490631a541c6834b0cea0c9419588f313dd1a561c68d85071a34ac4618695071a0d2c46f8e99120a15342bb832707be2dbc41883531506182445b88ce9063219441849059eee0c9c1ef88310d062c8a418c6a9108620c43f68adb2391237e1a58e9911bb079ca0948c391860f7c1c648c38d2a0e341938b770f862d9a34ac2c9071b0e3434a48798cae27da34ac69510f22cec1998add11320cd44ec487998ce31b462f87c318b91a566368c67069631ac43c869511862f5c1a98f77150615342b585770c1231946308681119f40a435481bd0fe650c41bf48c398be1a0c59d86ab06661fb456e87bd066a276404c928d0cae390c536469590f2317c1a58c5d0d2a3ddc2b585770a2121661098858914b0b1c907489f883e25ca44cd00b0032483a28ec099277e063c20f851c910316c4a064879a182311a439c2d10e31219e214883186520c9c55b442995ba0ccc59d434b885219d41a5900b1062210e193929a906319d4805882193b20cd459d442988520d2c4188d85069620c41938b6d06560c9c194834b09362adc41089b6906331b4631849b16760ccc19a8add13b2208604c928c8beb026413f434b86960e3699f8e9886971ba41a5838d07be20841d688311a3634b42fa89f7106719447274831875a41643e087f30bea48c468e482185920e36633838d18bd007e00f935e8f874b3c8f546e99d22161c6dd46e58fe648c234acc6718da2f5c3418e4e8beb4dec3e1442998be0f7e1938b68871b0eb463683dd18d10d2e62e832716cd0cfe63382c9864e2dc2160c3cb248a131a14cc3ad053108a600484af0dde00920e0c0092135067e2b586cc81430eb4666409ba6763112030c53b085e46bc298900d0962059202fc35324310176315923280b7031c4b090e701422a72028c0090132453416082c90a92269c0c78f8708522172015c0e51e9d005e37286a88013002404d850f1329002600493b9108500260049136802b395c62280138a9a4cb2004c50b0056004c29c9143286a002419f83150a7a17d446f86ad0fda1e3c0e08015074640b4418401580c2016c20e40138a16002419f831507be0da428380131186226443c88a51ff61fb43fa878f0f6e412c27d889f230a153c4178171021d004e494833f0056142c0048315033e1ad400b8013002a13ec25982e50ce616741938905119e4e14485400989f600ac285838d067e0144885819f07be017c02d88df0d5a1fd43db8507001206f42ca90230a9a0dd43684009867e014488588df0d5a1fb43c7805d00b600240a9853d020a25bc410402b8a0e00aa004c05d00b6004c004893a838320cc19a889e8153070436e402b8056220434a402b867e0764015409f845a1ba2015c22902960644015834b067e06448b880a900be016c004809f10ce0dc44704867a2e22a3c35b88671c0500ae19f819122e205bc202836900b60d2c8cd86b71e92219c0cc8ddb1b5600ac430434b80c2016c00b800901321adc33b910084530d2c02e805b09f6054c082838d0d5e21cc3f688dd0f1e08a2439cffb0fda1e3c114882190e62262114d1e304511c4e2a98ddc87cf08b47c1438b8e260f9c1c584b88697142c19f834b22851a5634a8820a2e3002400a91770d6d22061958335110125be825896ea2bf14dc35b51598a72470a7a4c05f00b63d0e7a18e61049a3d2226dc4d302f2136a8a9d0810dd61cc21f3c46107cd3cbe28984368acf159c797514d81320a028a1c4fb00a125be8f1896ea26f026c4ca51318b3e4cba4c6c4991319447e3b2866d235d421e0ee93a8935726ac9628ac291bf1a0434188de8a2b078c1c0442188423a6c28a8fe88bdb19bc33586710be64d642f648ab883e3fda210c8ab08423a4a80dd01b18ba1214635501b8902122463e4ad39626266456945af8b5e07e42e54f6986b62b52687cd0f282e459a7acd01b088a17fa3e9c43d0fa528567ac8f68941b2854506855f143d3e1e03e8f8699cb33945c983a717051e2e986911f1755179676681791ea1178e1938ae08543064429e928e81fb016c01f81f9041244dc037878b014e02b4057908701fa1794150838f238239941fd40fd82a207e489b803f00de) (ReplayFast.packedGroup 6 0xf4a178c9351f5e3c541788f7c960f40b458349359676344468b8d2691b33f2c742840d1f75206646c893510323a0299bce851f96102c7e151d7a3ae47f495e47c58f8a1e326a4c4811a9124d649a84071cf54276060909ca5634d44322525d8abe1b0216fc3ab26ba3e82009c2df0026497273ed2b120b10b6e24182da94ef0e041be91e1053a29da690cd2118890b6e1d383e105b527be4f7890b1cf94b0e1e5811b22b134b696186aa99bf1a740cf4cd999b20eb466f44d19a5a1342997c32717a94cb65ed8be30f862f62993cb270f862c92984c325163d4c1e1a18f94a60b195c25e487990f21362837c485188a476c72b864508da0a2c0cd906e9a5b086c696451da0964314082851c81430ea405052e996a60c9c624527fa4fe2d62973c3a30b9d019e2a78066a56b0cc495a52e1a29a00ac2fa52dd845a2d7a49dc6171276217296dcb911c9e2e02519ca3302b2084455a4ecb8b023b2a96ac08d01850e6e2f0839aa13342649c8403b83f200ea78ec4051e391cde2da8736a47306cc0b445e18d361782215c53b085516b62d692388c4b0a2c3124c478952311a01dc00f0075235e06888d6a5a33eec7e184071f953fae7f28feb08123a72964c3ab18054b1e1d583a918e14b165cb832719194afe194833316954ae68b3857f12dd178e2f18abb06522cfa2f1c3330bc533ae5d0832d19d514761d1851ca21f412c8e5910f24394ade921929316c1490e1929242a55733bc1968bb6a2e345c4629832716b9498e3af9329264d0b5613b82d494cf1a0c53349a5a4c6269419489b2a537267494cc32b14954a5e917942c93cb0cd419389e4a52b1a043418c2296f30fd46b285a925561d7a4f8cb79257e27c288cd29722314a2e9458b5ea51f0c9c1968c5485230c9c1968c5283e307c414845ed8cca17b28d3c683234d077e36581de984b19fc61251f3866e2bc2851d0a323e54a369468329064e2ac2946cacd06662c7a66eccdd06763202922d245168e0ca45615271815a02ac05781dd06ce2a72934c07706264fdc55a5263866e0cac559475f8d3e1d7a612c6810d063092634c32718d1468e8d1827aa4b72154563832916952b5e56b832917cd495639f83ce8adf45142b78ec512dd494e8628bb082c712bc0b18f1885931a9c164464d919e1932922c32706662ba291fc37b06fa074c4674145828a052c1be44c18cee171c260523d8ae2030a91cc3b90b9148ae1f4912b0c6210da8e2d20d238912ce79a9069043a12cc8105225932a505290fc045009206420ebc1d7032118a62d4925f071e4bd21acc3590c524942633d1ff11dd04be097811318cd486e5628329169121561998854a4230ccc57f52058d5a1fb43c7874f240a0baa1e0c3c10b9d483e05e8a7781560b4252fca7714bd47168e28242a4070f0489f520183b2152a8ffd4050b520f2c8854395a41a0e528f8c1bd0f11187e30f9252a39f29f41968a58a38b0a6c13d51c38cee16ac7f851c1a7de2d5a20bc41701fa497a8d4c1c3222d13062608672a3474adc13e519786720dc49ef49058b9e0ee448251918d4e144273ac55728210d6e34e835b1ce945c6192832d168d1c0e381864ea2d311e43235119a23235da6dfc4a91b7d081e1038602946345c41938333146114d694191690a6945c652583291459450e53d832714c5450651d8a56a26f02ac9aa4047808e064289ac679094619ca899c5572061442e33c88c313f944068e28802a1d70e8c81650e98a5a1ad433950e780ee4c22860c359018514ce2c581b50a6527664ec81c318c9426e4ef855f13c1414e13d912704f92c0e2ab8b02a09f006483c503d8cfa154c818503b864e32b2814cf7708f22a0a809c557021d017e18a805e9f0f079448b4d33978e344e1938cbc8ad315a47284d05847a4ed2633c1611a652f5e1a98f8696f30cc419a8b5c86a30d440614add8aae059a55bc90b0ce523ee2558adc9043126c80945bd890a3412214cfbd05930b2447d832b059220821efd093236247840dd8e5085933ae42de8e991f6e2de4164834306c21824194832723162ada164c5bd1d320b247db8b7920ae1fac7ff834b18ce317c63281d91a260ce43ff87ef281e15346308c630a7a473c0af912f23c21f0c62e888508510b262818e990b7a3edc5bc8bd705921a0c0f08e8f0a9a374c1ef83271c9e2d9a5ebc1e117ae0ce4689d19308512f5e9c687fe96f30d2c8664b3b9a22154c2af8d12964714f48e74843813215240c645bd8b7a4a7236dc20127d116f675c8fbd06963a6443385bd10860c9c5bc8b6916e22dd4591867d0686393c6fc83610db62d9c5b98609214a2db236dc49b0cfa393c3ff921116ce154c082809922e62dba2dec8670696319c62f8bd7167631bc344833505b2415c4ec87ed0fd616f46318e4f239231741d18099131516f63d1849b0db613642de83a3075a310462e81050a39404e2a980668a3b152428e4ffd8c5a18bc0614ff98c5a495423791748d2b1a548ba4fc58d3615dc3684fb796460c9c5eb434b86964a727c3c69d062a2a127c1c62b0e420fec7484f59815a404a7a7c1770fc93b2e2bf80c286eb0dd467d4ec981ce25ba536c32714d910fe21f8ec9087a10ec7634ec99f6e1104764443f9d963f1421f8fb89e931eac4b74eb3832e3a7e01788609ceb15cc3684d098d3615fc6844e658da2)) (q (ReplayFast.packedGroup 6 0x2e42a0ad0570fda1ef43f986e3281a50a43c7877f28561824754942f055a42d484a9414a85f09ec140820101065082a15d0570fe61b8c6228361168a0d0c59654298b3e4bdc4fb848517215086a0694150f86461c75d8b94a82b2e445dc92ad0b624e4c5cf4b3381de22bc4c9941f15c62c8c571866120ae1fcc3719093057e46c430087e10c122a241b08b3306862d2a8d8c54303c209cc8b9818d225e052c8d850938a86424c858941504f5507e07788af1326465e16391969327264c8c78b7120ae1fcc37187ed0efe3dc47808485188a425497b8609055a0a040419187083e45d4a0ccb49282f0cac4e252afa55e2642a06c7c3172d45563e18ef0932723c45b890570fda1e3c77892ad13263cfc27d8e9696e326e41958b3c915f03bc4578b710cf24554a06537fa2ea460e041841f230d2dc64908b83116a415c3f6878f06d22e4ca06816f16e22edc8098ba123064ea45d65183a30640f421d90c496e350345718b23862a38aa457c921170624845b88bb701de22cc45790570fea1edc3f986e306d250340b78b2320de2f0a591cb2f20ae1fac7ff82c71da649e419c912f0ffe503c857854d175a2c8c5d04b7192422e0c07789210cfa5034a0b850b1786296c9bf8b70a82f150c0f08ed3232634e4a0ad12f231950364908ebca7170b1c76993d504024e2a077c0ef214531661d68c591c9d03be07790b39d7226921f6d0b307d9502e5c283ad1729501e55c87c315753b7e3058edea8030ccc1948b4e87db4b8c24083a90aa6155c22183ed081d03be490924501de0ccc9d083330cfa0ca47278b3ea7030ac484a40ef8cfa4e0472780ef157121e61d6887889b3195c26c53f7875a17129f9c73f008e0f429f8ce590a014fbe0a88380a32f07641bf919707010a9e12382a706f54fae7078e17049a36f2968c2ab06fd4936870924c884310840a892d0a7d338ac35b53e380fa0204298535ba3423a8276bced7094627f2881c53d2205013e049804e808f045c02351cd864e0c945a946a39dbe4d6c30fc6090341159e2d586050c3e0fa212cc6a30a6e09642b351038aee47324f7c31522050c8e18a832287970f2c1dd89ee8237151c006811b1af94b5e2a392d6a7bf054c099851089d723ec012867107ee13aa06ec1af01b94f6e2bb8f768acf14dc2b34eab862a3aaa9ebc67722bd4f3e0ec8d24847708ec3f053cb86a62a0c814835b244a299a9e4c3530d3a2a129e2d02d19354efe244903ca7734dbc7fe8ea8a6d30c9c6584d099a124da29dbcca1218a321a9d4cdbf1fbe14f46ac8c47132a097c13d53a5864e2b929d1c6990029494e9298b96a7432ae41948b3ca7332afc1948b42a71b0d0ca07496992d22b029b9c7f30dc61fb43bf9372a717204c4705389964e0cd44e75387864e31c29c2c335139b0c9c4e6537fa6fe0ab42418930a6ff0a0413d8e6304022382854c327133d36163138d84934b42a44d2537b88f246ca832c1d303c6425a6e5c42f0eca14ec6da8479017e372a7d9d0651f654dce3e78c4523e7107c8f9536f811a024c7fe870aa3e718248d94b1993322c624d7c9af23e627b24d7c329065626ba567c999159d253630d894d12e608042c385f0a247108420e834a90771a0441d42798b6218ac9c940a780fe01ec05380b304f1425e8698a66a0e341c484b9122a6d70f5c92b86028d2b16c434a469790a21a5c3014a758b0e108420e82c8946b28d45384a678c6618c40614a3594ce0ca451a4a7194e229d43e18a6ea6d33b2c4ae4a378f621f5c00a42d5808a0b5251aca3f146a393c51b4ae9959a2bac6eb8ae88c6f0d5431b52238d060b74911536598fa32e43e18c8c9efb1a643158f7d1b754d8e34c862b1b760174367847106ae16127becf7d0d6d299e3408a66a6c33c0c92f535f8a9e043a9aec485130535c624e936e987f35c4613868b187d35c6346868f1ae14d662d78244a6ab053ca0953538eae22329a8c2b105753b26764837e8137026c8ed4d1f9a3e47da9a6c4a925414d269268458a6774cdc1a54391a4560e4489552c98eea1b328b5c889200206d436946f582d206cc37a40e98afa03a2872c431219318c42ff4e81886e23b474050bd88e6372a7d7c6210c0124d61d383ab13fd1c2e49a807f03821c2c0124f7d8a3e1b3278ac4791b6911ee28b8ff50936353219dc46d0ab6059a078c33b08f603c272fc54d0c12447a679c56d018533062d886011cbe17ba5f6c3d721f617fa103c3d7040e008c78a433d867a0d0c1a08c48867b2f6419e8bec987316dc6608d74867732d4679833b18713dae05680af0c713c562db8f149a7f03f499b43ef890a23aa1c9c39707de36d211bc23707260cf41a08bda84cb181413285fe9a0f34fc683420787fa495c1eb80c1040d3c569d185fe9d13008429c843502d53a0631886d29b0f1a6c318937e9b0343246c04d75885a18126acc43322d533fe3208d58998733fc6618d870a9e35d2693c4710d992a9e42f8aa688530f342144aa78b6223ea26dc4db061107ae0f585f291f7439447d802495272a9c240848915252a9e55384831519349685e837e9a0f34c468384851a491b6e30d89730db62532440c61b1101345e7b58f85049a3a22688c04d07a12cee7e58fbb08823b323f0c7e10c010a969648c0884cb0a9413249358c02180c04081c088531084214404b8096) (q (ReplayFast.packedGroup 6 0x20a2003c00701b6017c003813d0c56001c265842906ba04f4162835710b6299a1aec00701b6132c9148429027a0d5c7ef8a66827b001c2148357099604f41ae923310be259c4ca435d800e036c26584290b3604f41ae837106ae05bc72c885b1ece3dfc7a884111329060e0c1818c882311747e7829504ce1ae4218847108ea180c7e5855504e6035c30c8ecd0f9a00cc208443188ba3f3c14a80570d723f343a6819b0b0e15547e588b90c32035c383413d8b36001c21480db027a132a0c1c19101e6222209ed22912423f7c140896f012604f423885ff0cda19bc33081c10d6e06140c1818707020504081413d81263ae475492290d9a1d34334866b0cbe10c435b8185004a0f540c18187070229d409e81028b37001c06d84cb08520d5429e8fdf0d6e3c9432f8bf889b319a49e0442989961a9c003892101b649e416282ad09b23ae421486090c56216c5338ad5184a0aec9b2832720762f0a214ceb924f20afc162859b0d9e459c369865f0cce23cc2ff86010b0e104c476844504e606241be8147083a10a2265c4d91242036c265860914623ae4946925b248a1a0c9a88845280d181e0a2917289971a9c003892101b6136430386c90e3a1b541ab88330b0a4c0c3748a3103b20e0472c84ca9067001c06d84d90c0e1b2438e835510fe20cc518487f8b6236ec9c98e6d0ee920ce72c883310fd1c763538921000e036c26c86070d921b5402e86cd0d361c7243fce5927e2419c4b1471d9cb228c449092450e3a084c7b3883386e2132a38ec0db03b213640b7836910fe4b5c4b4897d18251b561ab929112fa3944281850b0dd2477421446c9a4f21b3c8b386d3241e4c0c32f8ae30b09181e490800701b6136445a8607248a41cc0b7836903b21b54364871d10fe0ccc51a8213064e392c570883315bd21fe98886ab0fe61fd437187b72076501c194888310fe2d148378b3c8e3b14f438e46d58daa1b32303c00701b6136445a92790d9e199c369907303b248640a5853d0f12062c77584130c0d22d677f856b0da60d542b48b50908b0ccc1938adf0f862b8238ec6790946141c9f98e5a89b33be400340dd8b62080430040db800e036c06e8449108a2f5a06ec00701b62a0c26c80dd04260c9c96083350c56279a06ec00701ba036c541871d0c1222d478086af0fe638445b848b5917e2f5a38ec4d9000e036c8148353134a0d6c38e88b504260c9c960833513ce20b431b8ac4916b22d43408f3e916b2dc4727881391e23bc226cc00701b624844f288b517ad036e53880db270a001c4d280dd176a2acc06d82130d061aac96090070fda1fcc2ce874f09b25074371832724ea0e8c19a8f71020a279c8ac862b15123e449b140db800e269406e8bb52116036c75491ed10264c4413c91a690271aac3f687f30efe2dc43718f011ee24254156827b0502020c40991871d763dd2845d08b0cf6213c8d3508b8d561fcc3718b711e023dc462290950c120ab4367827b05021a644098f74a07750345c34bb594e22acc5da903b0d561fb447884d8a0771a0c9c24e07963e33ce19589b0976b001c5598cf3134a23c406d9145176933ce0038ab3211623c45dad3110d561fb43c78ef11e7e4ab45b8459ba69e216c2cd4ac5a44a030a06dc3570c5618c442d883f12de265447080db05012ace4908ab193ca3af22cdc6d30ae215cc4ca90f881bb269400393d50b360d4c7bb902906b203748c9459b8b3629c6224929a931b0cac4ce459ba7162692224c335215103be5588ab3158a2af455d82dd0b3e2632003c00701de11242cd8eb90e474fd419387c31921166e0038449074b0cd419389ec81df001c22489211a25001e5da8eb901de166c7038bb520ae1fd43db87f30dc61fb43d1878f0cfa11244908cf320764e1c9d991c9064e0e941d88a7126ca240c48088ff042644249608c410b46076463d810502122a2400382610e46443c63a853d0f1207349b78161031540ee49090570fe61b8c3f6877f0cfa21e48cb8327258a29c4622909522121824156859d0502460c2ff4cf381de166c7038449124240ec679832718f133ce82b87f30dc61fb43bf90d5188a4254304860b055a0c9c65b937f0501264e77f856919e5166e0778bb515c619840f0854313262c8c8d886010c12059c2a6859aa7530c9c63a5197a0ae1fb443c93ac9c0f2ed48cb80ee976b415c3fa87b70fe61b8c224836927522ed419a83271e023dc495289db104e41ba5dac0ef058e4ea42248bb51c0e24e482b87eb1ffe0cd41938f01255e278226cc4d924452ed65da844890f31ef443c53a98892248428189e51c0f381c911c32721270cd44ed4e07a0ae267e3f684d98f7a0cd41938ef3133e390c1d684d8976b24844f24b338c36462a457c683183911262248921178e2e2c4578b33177e1f0c5cd81d91c0e13c40aa8ba9230a24e45da4b33889224845c58bc70a061f0c5cd49939d56424a457c449112b272c1958b4e83ef0d0c74792230a9a07da224cb3301de22bc4c984491d722e0444a816f20ae1fb43d1836916f62cf48098b7d27522dfc90e8553063e1ffa224c0ef1666507c45789931d72264c82b87f30dc619f4a06941508920ab484a8e4f1721112682b87ed0f7a1fcc371940d28521e3c3bf827b0502020c224841f284218241b083390dc15086a109175241911268c38449075a) (ReplayFast.packedGroup 6 0x63a1a3c503007204842dd80070a86078490f822103f6082c2dd86af0fda1ef40fb83270b8a4b1c4c041f78b8a4794773940a80ab487c11040398b76001c001820b12fa048435787ed0f7a07dc62081051c9617142ce83a30072151c8ac84c71afa09d4302860108e60e7201cc039000e082c2dd897d0d5e1fb40fb8e4b0cae16749608c41020a0c9c3f58fff0f46000c090805518ee1c8c30f82a485ef008c81742a590d6076463a8c7b0a7a07343c48463277101560fb899f00721abc3f6878f06d204840b78c59054a4b143fa87b70fe61b8c6228e5700aa26d435d896a854b1abc3f6878f18b2465c6aa41f7800e082c35787ed0f7a16ec4be81211c9617142ce83a303ee046496b850722b209d416484210b0e18120fbc99f0072001c1058e4b0cb2195c2ce85bb0d5e1fb43de85c525823b3c3f587571ffe1e8c1b4812102de19ac993903b25b6502c30f884d136a2dec5bf898f20260b245be869f09520fd40fb8b3c80730d1c2dd80070242082c4be86af0fda3104082917304ee3ae409080070b761abc3f587570fda1ef41a381e10b1e082c0b792790672392c62085c50ca2196401c8ae30a160b241d4898f054a37f470f874d05ed0d1e00385bb024207842a1921f044207ec0ff80231dfe082c4be8ecf0d564b043f687bd15c623c475485c50c0a4e54331940b08e63ff42b6843685e716ec1939364834f415c3f58fff0cfa183c924860b266248d40d382bb091a0d1c3a340558fd61d5c3f692cf136a015402b82f311b526d63fa87b70fe61b8c3f6877f231241ba4d8cdfd1c6636f47598dea933f463c4cf48139026351a4cfc5bb12fb087c003496794ce40fa4a6c3611cbe1ffa2cdcbab06762e42243c09707a504860908ea08857153488f40b18b6214ec276842f085645d44a28261004a02c491b8ffc82eb0e9444a4121933e26940ba81210d06259a090c59b090e04842dd86ab0fda1e3c4a68335270a0c9c77982d913c225f4825849b06963c9c3f189e70b3a26d49b1494d8fda1ef44d883a30b8a084c224459b890e16ec9c28ef30d061aac3f6898f1301121e24383a48adf14ec21790490cc619842968f190eca06d491b862082eb26942cd856f024216ec78089671de21a0c3578e350fda1fd41d183ab0f461edc4d8834b09f64d8c79f894d02ea26de1958b42936b18ac77383f5040249824d8c53b085e41244c58f250cbe1984048860504be2fe22cdc487112915be0908eaf090e22542b7850b0b3515be6c3856e933f456c09049818a160d2a4a6c9b3136226fc4e289bd05ba35c240fc32713d113b604b83bf1315121e82b87eb1ffe1fb43d18981129a267c4db8487066a0cac5a18f0113223dc43058b490b62187c24e849b168213b47784487936e267c4a6898120ae1fac7ff87ed0f4619f44e689b51322154c3608f7112ce182c1a184870b62187c24e849b13be13b440f49cd93023c024dbc99f129a260433e85bb059226dc19a832b16863c042a9875d1e7126de2dd82c90cfa26d44db85530eba3dc24dbcf1b138126d64df832713c1267e4d29227231618241b083392326074c0f1862091772db44c78b8e8c3f264430f88ba929b253409049818a1604848ad85410d6e253482b87ed0f1e16ec16481e71bfa2604193832b1de20cec4df49818f1e25f419a817b1de2412c5a1497d93c20cec4ee4967a70a381a4b1c9c717622e5c5dd88eda09623b490e494da092198c330887e91db05c48e548b5894621fe3b291af108b182469b41218b760482420c5571415207e5018a01271a2772409c7c31ab9121e50e89d3142e4e344f3433b87564312090c33b0242488a1d7c32713b50cee5b8812182420cb475a81219d42048419a833b02421f34105832b075e455433c8b4f090e19be31b805d0c563df443f9362890f4b045a443af8f9a082c1d786ab0fda1ef42e283ad10250ebe3418b1e867719f409087cd04160cd482b832b25821fb43de85c5075a0ea4409915506762d2c16484ed1e0212148998f6c867724e44a68b4882433a843e6820b067604841d788f1270a4b0434186ab0fda1fcc3fa8c41283a1b8c3db810507460ea48ac82c909da121c3379363144a2874508935d142d19be452821e890f287c513894d0cdd0ebe4e68683133e1aaa19dc121139626d44d886830f9a082c19d867925821aac4e287ed0f7a17141d48841059213b47be93628677393c4dd41218f9a082c960867d20ae401c3f686590f7a1d3c2e283a3075a0ea4090832705d60414779915906760b2427689e7129a415c4f187f50f6e3dc484d8e56867713fc16441218416415c3f687bd0b8a0ea41d683af0fea1edc33e90070b46168432b89b11046207c4dd89b71082270427689bd0fde155c818883b06760d241a38487024241f2420c3ad11e226ea41ecc230fde30c2419c35b0d3a299c36692510ae2430225ec3ad097920a62d889fc8f9b001c750474d81aa260238eca55157a19545d142a3817a0a8c7d747078af610cc3a646d594360cd45db466f945620f4420906e8cd72e6c3e18b8a8c330ea4686459b9e7e1a0474b86a90fda263c77845558656325a265cb95281638d2238d28512d110c62518e888163003405844298b6e4392208c5b71ae9075e8ab81d682c715246ee40b18162058a114d3e304510d760609128827b1a1c70440db9e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287e661802913bb277488c8d6e943b087c0fd9357227d285e92b86468a37107c28d435da2560d748fb4a119b820fea179c2f300c1280e5f483271669280656c8333166927ae2cf85dc8fd309c410f43958fda1fac3d18fff0c3d08ee906823b0729117e10093188877117c21d87e893cb143c98d49dda23236020d6c1ad035e3cda4e9c0bd01560b4a4e6c25f04fd26f606090f493630394169499f853a41124c9ce59107e4112268c547023213424c7c5ad14fe24124c0c5850d9921062a98840920b3594012821b120925c62a99051209525ae2d587e082d714ec217816a903b1a8447789750c52013440e4961874644fa4acc4a30cf24aec97848e78aa6221246dc557110922ee66793910b9122162c991df22d921b699c913e886307e41ca42c1894614e42d5913508620b04485486b8b92172c0268d14816f0df409d80b687730ee41e4890a8ec7020c3c4442d8c2e21741d1841f26810fde04880e6877f450451d8211157d0ede81485851eed02561df809513150e862d883f7085a0edc1d0474d8a9e2ec2391c3ab16f51c766c58b4d066a27aa389c71315920ca45a6471386662bba36dc48902791b268808eee8cdf1264345865c8cd7155c4b64651890246b230cc5bb18420eb430c464d9a0e36546a48d308b3746bc21783668ae705c486545458abe506a298cffd0bdd132e2dd8a32891b3ff4300447984c2063a020ce6300de010422d411b8126046a1cecf090c0a18b41ce442787560ea466a44138a8a10441db842d04ea11621efc6711a290e4e2d886da80970f4c025937686f319b40e0816110910d9e78a85fe81e702642a492e10bea45344d3818d04be098407982d31d4e492c22d4363a51e4a2a164c1210d4e00a418e8e2b201509e60a7814b134d08a67428fb31d99063e29e917f045105b6254887e828b412c5ce40398a920f6c0c68113111100de1f88392805300e401481210cf2402a014c121007200a401b81d90a9240e48068099134e063407982c911121d9436591ae806f04840ec803681af11d423b86d2806f00a409080390a921adc13c838101ae051401b816d1e92023c0a583da82db15fc21385e102da08ba01bc1210072063c13c86a70702152435b814506d205bc8f386af0fda1ef401b814b070100de0a88511080a0d8c1d185c51bfa37ac6f18dbd006e239a1b1c405136105160a28380868f15ec31a923284f3035c09080390a9209e206bc029024200e42a4836902de0dfc1a3807b011e1adc8f486d10d9e11e414f82d101864df47768dfd1c2e38b40dc81b51c7a37ac6f980d721710d1e0908039005215241ed818d02260b268f486d1036a40042948456854b10bc80040298242076401440ef85ee343a014c121007203bc04c8549031a00a48978279110900a6090803901de02644d3826706d205bc0a58f511f623b340a4819910ae00a474242a386e238aa13cc37127d103be1648039024240e407741a7822e4dda077c7ab007203bc0c781210546069c0ef909d04f20a920d3c1a70f5600e4077818f02421524151842f0eca415431681df05a23ff415281b5231a0de20efc42f011e25620d3c18f01de4c5c35587f30f9200e41b485bb05461d9430490350746077c199832715d22b9c576886d159a21bc57881a715d50b260ec8120854b10bc3b282f31ffa36d2151c1210a921abc3f6878f0f460b2435787ed0f461e3c090854905460ca415242a3968a0a8c5a742f38a9210bc0af8530854b2b045658abb0e262afa151cb3f0e262d0a0efc3dd243503be09080392072446c93880ef04f249e416181df088a25842ff41df824200e481c80ef04f2446c938854906fa0a940da918c81df048401c9039223649c42dd818f043e152435b80ef05460d9c0e781df1c5237dc7008a150b22389a0efc0ef024200e481c911b24e20a8c1b381b3028b15248c640ef824200e481c911b24e249e40ef8039024205140c780950a921adc806837d235e04842a480ef0d5e1fb43c787a305930ccc1938ae515ce2bc43898ae081df1abc3f687bd1d9e46bc61c85bb043e04842a4918d02aa0b2418784fb17f61c74077878b230a4b6470642c98f461e3c09085490b760b241e9859b08a6107c85191a511750a9681c911b0c4240fc54e4145824200e481c911b24e215240a282a31fc20d9a0a2c039024240e488d927124f205140efc1cf0c4240fc4674145824200e40a283da831f048401c854903c2063c0ef82a502423bfc728856b0ae215cc948808f1e92030c858829f0d91077e09081e1007215240ef82a58132063472881b51d2a07842a48099031a14a480b41df831e048401c81df2072152435b8eff04f242c4907930327ce05143b14279837643b41b341df9ca204820c7c1211dfe078401c85491ba609e40c786270ae2077c32642798132464c1b1918a831f048401c81e1201a40e46e9854927f2063a0fbc6210c8d063e77f927107be264c8c681b524f63eba01cc1211d720d1c01c85bb000e000c105897d02421abc3f687bd031e3104193810523ca07dc0ec8c7b054a19bc315851322d625c20fbc039133e1abc3f680070416063c3de91e5064e1fd43db87f30dc61e3c1a38c5905e6322c9d18c86831f00e435787ed0f7a001c10583470b7625f409081f723ca0804130827509960884337805d04f236ec02486b50826) (ReplayFast.packedGroup 6 0x278c9e481d9196a245c304860b195e1a842d88307220e054a183c5b10d4218240d881d909f6325424c8919279232d482b87eb0f32047c85d893d10760f642af8ca10d7625342fb8007210a0c1a48bc67d06c20ce46fd86e0904b0c5477a4763820a1d8c9de8d2919291d8e27d81b1922e06c4658876317c22d1419a89e3065a31449d38315148d1d8e5a282ed0ad632cc0d88cb1122e0d663b18a72836329cc2b58b4b0a2215ac4128caf131e15ac6598b4b104a32bc33f86a90fda1e3c48b8919168a0cd44f1808b1ed206c41ac80c3170e440c9db4b8796964ef463283a3074e417463b4825922e4df4045882496eb4e9c7804b4b9e0235a448b4ae7a6fa022a4c7ca2f1689245e6568b45131e15ac65986491e02245c082852f03b2269c8f74917865a314402f8cb520ae1fb448b8c40958f49b4780498f931e29a62b58cb294930cb41538c50931f32b4324898f168a24645eb852e931f32b46328c7707522d1465a90570fda1ef448b85c48ec714bc3538a2f195e2f847fd87ed0f1e0ccc5738a4918ca16a43f986e30efe24643b18f9f124208644618f2b1cb6263c1d186a318ed1d8e63293bd066a278c0ec898f18ee120c1d384bf276e112c08287629493509c5bc88ef277a43ac64a4a4798ee31942418fca945f32cc2978029195a32cc5f0822d0ba23fec49087f30fd64d64105873d0eae3dfc129931f063a3cac156833924f119265a280290a5d166630d859909de192248bc21314e515ae153856a91bb0aa44ba48259f022d122b5cb450a5f0cb462842a7863605f435941e5845a3dfc0edc005054d06a630592f8833f504c0cf90ab19be15ac1ad88250a6e076c85e8f86818f031c8fa8e5c833f067c0f2856b0da61b44334852f03522094533419f83ca4f5c412819f122e11dc2859355029a4cea0cfc8dd033e19a429791d521fa067a4fad3e71b8912ce2d48975123e12ca4eac01b001644e24e3c6771169258e9d789a4923f4f742e548bf9d7e3b041268e48917b19dc8e948b595c63a82424c9d51669080e33b90030c9e16ac33b82030c8e17248af90b68e9b4ffc1f4446ba7ca3a921f2c6771b59085648f8a49145e0854534420f948e2abc58b820f178d07a649f8e00838728540e1815883ab24fc7b341c183d2075431b8d0b018505ae34583e507c502a60e080a9026a1abc3f6878f12c2494a09ac1350a7a3dc209ad19b0151041e2a6818e81534adc0b58ba503822e5c1b48849177602a40b781350e9a043a054cbc302d62e940e08b971d061fb43c788491776478c9568b8705920bb43fa87b70fd61e643408499117a271c0838315116a2f442ab8add0fde46f41f184d7052e11ac0d180a8916b07045e1816b174a2e5c74187ed0f1e4ab45c382c9117e4f2209ac1c1172e05ac5d28bc31d061fb43c792ad026a2e1a424cbc302d62e940e08b971d061fb43c7850b1f422dd20b5c16b09ee2eea0b5c8b513ea2f0c0e08b970f862e1c1648bc924621fd43db87ed0f461e3c5a58329158e05ac1688bd082d707044b183a324a612a4424894d155a05ac07f8339236927d65e18bc924621fd43db87ed0f461e3c0e08b970f862e1c5b089f517a20cbc56389630746494c254859b0cc241224b1c1c1172e163c609903512c527d65b081c1172e1f0c5c38bc924621fb43d1878f1b4e494c1d1832f13ea2b1a45acbb503822e5c5e187c30d5e2e1c3f6878f0b6230841d19253095237a445a4c2183822e5c5e186af0fda1e8c3c787c3170e49a44fac9f51827147404c898b17612ed60e08b97178600a43e186af170e2ed41d181c1172e39a42d88bd117f640d45d84bfb89360e525dac1c1172e38d45e148b590fe2f420e0ceb91ee105862518161116a46640e043c5878a44fa5c8d0dd07d12dae2d485c91e0637821bcc04d07a2141409342d1913a2f5a0b6d30305a1025604a837902d9147624d851c8bb719fc69685da96a33bb47af4b1591de25d46f0804d22392bbe18d8f7e95d70acc1588a4c8a8315042a187cc85a30b444b7914a95d327f49274ae58312152a570d2b921dd2b667c68fef0bae3fa21d7c3af137114ce29985828e5f1cbc37b436d81aa0db23a4c0eb0e912b3621c83cc81df3ca40774787a1a2458221dc43b0f0e1df430a4ac582f241eca1145af8b5e4ca2560c691257a44ec3674abd8022008401187211e1217fc38586950402161c94f4abb9bc61ada559cfa30b350bce0ee8d2a83bf10bc1ae4135885e077c1799039201a17fc302813518652ab6217885c82c3058425888488b7f2b6c2df4479850209ec0498478928b024c14043c9a06a16ac4a2826123760f24257498f931e020442e498f83b2263a54ed3e72345159e6dc8567227d1e562e18795260907d60fa940e93ab27540858c1a8ffb155c3fe8eee94ff19fc898923094eb144c2c14a1d943a172a4a4c21f1c1e24fe4a48a75127e4b945644a75955a24fc58a464387d246cc2c38eb082b712140ad8642855316a434992f51c9a030415483fb237d28ee18b93c8946b082c0034a338686223234acf0904021a52515cb6b064e31820fec081241207f421b81f7815e02fc0fb4a278436086401241fda6b619dc479918f134903ee0fe80fa92f73e94749824f1f15132e1168fb684970a1c125897a82b3132c0ac8b5d041e2bd220bc41711dd289610f800724d1)) (q (ReplayFast.packedGroup 6 0x129c3d5c8c5064e24aa253c675094e23cc95144a78cea23cc9524427a44e01fa1eec1211d72028208dc4a7094612942dc811b004902863d58a49059200a4527842719aa2fbc66680a10d0612041ee86ad19c21fb43f9877f120a110c44f8ce2884f0b2401487c31996109c71a4a4f80520b2466c8e35277929265248a59149e0b2401492e9005220849e14a599d720482527c02909f64704524c5070f552086340906325591eae192832d05922cf401487c31fb511e67548358869f0cb41a743598a7a11e490f818e86a32d4c1a7c32516790cde193832d189102561898095000e099c2dd821e812b456c1a7835104ce2bdc1a88095066e0ccc0918267065e4c3c8098af286a3025419b826706d20d4419984710652178c8098b40812b099c4d2809504ce0ccc2f187c32741025613383510666415c23887ed0652178c3d587a323920d641d1809510422d0a1a8d401069f0c4c35786a700520ccc1a786a3150618243f986e3269639a41a892c114b90d460148a830c120ccc353834f0d461fcc371826d0c810d3e6698028816b0d3c1a840b397862e845c982db170501fe03f8081016602d48904a478b7208824f1c00b13c528d66c8822d1869286687182808b73008c2dc49e38036434c4f145b98b722862517c07f138107fe11081ff143309844e049f7819e38ba4f3ce45044127967f28fed081a3a724f1c2211d59270630090770c09242e9d48b7e8b8f19dc1dc85c71a2914d62bb8535286523ee9d38ea087870f0c1da890b0cee0fd42d485b511f518ce3ee869b12ba2b843198eca933f073c1bf498f83f2449a45dc4c9141a155c45d4969866a27824a2c201000a09ea3e0c9f70cae12f23cad39716911d4e1a1809e8ea3084c1d682eb0ea21d4c3e087948b7b12242de44ad864e3262255c4ab095a289c4a28024929b0a0401f858c927b0cd419389e6814708b40514919965e042c4e848df91be33ea48bc327065a313245dc54f143122b614f899e905f08b460348078b5618044b58f6b1539032e76180d90196391a3eec0af016a18c457045738ae620ba3bac2b521291ac634986b111764cda3b1c48911b51d362a4818b07b6279427e91e68dcb18b47c146c18d064c921b6c19906d9105e20b89748ca30e9c328456fa44e15ba2dac5b51a091afe6128c3e8d4702a45e7462d8c5a1f7234ac6791dad00de2db80368c934aec1e8464394da293a154c2a911de23741dd8b14894300b48a9824a87f31d3449043a19b2630da18bc123060b0c9c01d412396b602dc5dd918f08e102de5ad88ad016e2ee42d881230cea1a4c1828a3b0c5636ec7be8bfd122e2af45638774860b02dc5dc81230a1e2efc1828b2d0d1202dc5dc81230d2619d42d883a1100e00ec1a186bf0c1218042ff8abd0d2a080494f83f91e0249b49dd430596b602dc5dc88e3024502de05b8bb7062e2d6c5de830500510c5e1d0880716b60c5c596933f177e4c1c01d431791c62d6a05bc5d10742201c31d8b5b115a16ac2508bbd0c860c5c51d8bbf0476182c9038339016d190e2508bbd14b22d6c2e88b2d26b21d8a250c6e507432d6c39e86a3177a0c145968029176e048c5dc803b1242082c52c822d2462094c3f582ad0eae223419c92791e01048e5de8305165a3fec3f58fff16b600a45db867702462efc34c862b1efa2dd4321412380762d6c0148bb708e22cb47708f4b0c1215347548f01274e048c49086430436063a182cbbd0c762d6c238803b09422ee47348bbf060a2edc360832b07422702250cb5b0ba219fc2508649176d1a8e56386a2922f13e49b146a39702245c5db850f16de16ac37187810d460e9c28493bc922f2e04482850f16dd241637187810f82253c1d4859d0d45055e0ab803a90cb1e3c3d1851c904b18ac773825f15810aa64ba85ad05511d8e1168aee8b671a4c7fc8b6a8a37480c04544eb876a23ba182c03b1df6248410d8219177e415c3f58fff0cee22b4182818f095e153441488110c124f32182cbbf20ae1fac7ff87ed0f4600ec4568bab060a20443ff8609063e146c8d943059242086c10c86a10b5219dc2a6878b23862a9c2758a27060a16ca324c03b0d561fac7ff8bbb177219245df8f950c160ce415d82ad06561b844e04649950618247bb83530cee00ec33f93d319a62eec15d82ad1e020dfc97e8185035e30cc13e44a1977200ec77d92c10d4e19241d186c10c2e16ec50a43a192d2415c3f58fff0fda1e8c3c786a7115a16c43b18bab104a046c1d08b9f25f618243908ea922150e8633c84a1074220a2412c51d27791b065de8b8110ca2efc82b87ed0f461b04278882490cb017c78046c1977a1b045dc8a3525811b065de8b9f0d021aac3f58fff1702393c9de8e6900762efc49c8bab0f16127479686c0904b4b3c9de4763977a415c3f68939277a3c0455692cf170119261ee8bbc8acf19dc2d58a1d11e6159a2fbd0e110c915ae2228dba86b31abc43390890bc50c1e2d68904835714bc534403b94d200ec65881ab168a14bc1ac8cac807706c4183856b196614bc656803b284e4ef201dc3070ad632cc2978cad11de0e8c9be8cb50b5206c492381ab096a50b464a926300764c8a297c1ab0c910c1e5398caf03562d145248a2e835711c40d58c51231e29a45a2852f060e141c0d8430799622d140d88919277a1d8c18a88250216) (ReplayFast.packedGroup 6 0x3840bb803b066a071e487836913c24e9c63a89b50d5d06be07081af064e245465193cb005106be9d7832712d101664a98059195205de19380e082cb254c070811186664e92070c05916da2ecc52b80e102222dfc0b2850b024505965ac8485130904460708bb322c626fc3578507171e4b343f687bd01324e9c8ca8bad0cae16fa070cbb30222038402f93a700522eb2088c8a9176604445eb8b2a822301c45bf836911463fec3f987f50dc61edc2858123136e41ba070c9b7137d0166287839e807b493421b4031829200c403680e11ea2038c7cd80c51cc63b344ab8ef5007a17944d086fb0dfa1c3c38b872b06da3ec409f8f1701d6065c8be81c92846180c08882ed0b1e13241b484b506ca49bc288403d9f363b34133826f04d243747b3403180e2398c766806f0e0a00f47b38ef500b23f340b28fc308d2083437d8729027e053478b8f051ea2179407584cf019200c44d081c70dfe3e6c133836905060b320b2c0591f9a01bc01e8ef5128200447318ecd027e053478b8f051ea217940b2838707f5059606484c9158a16447e5405980de00f40068e6300b23bd4766816f0bca05dc0d781651e6501660378011070a016438a8fc2870b11d47e1805980b23f2a106c717027e1d2478b405980e225047dd838500b201bc01e8ef50e0a3d9c0138e631d9a110473b84070df6190c3b483b3027e3c5c10680eb0db10e1e22e8fbb1d9a11bc7e38fcb16760e1c3978e768d071a7c92f46039cc605247668957126e3bd22b4d0231efe3e6c1438f9b1d0a034415c874b00d5147e1ab82c513c625bc53386010c06199c69341c58cbe19ec0e286830ad2147c2974683a3d214f434e856d80522ac22b4c6910d461a740148327197246847b8453b90aa1a8a297c4a70da5147e30490651c09129e8d9851f0d6d113e3488712838b197c0e2919307931adc29e89a4838b1a7403c869910b60ddc0f181d3089d056e348871c80f33be41e480790d321a740ed8f7f06fa0dec8cd819f01ca0ab40de86910d3a1a6433d853b0a7214f425381c5000e1af435687ed0fe61e3c3718f710a5e4074193812302b62c92297c31702b630148f18c02838b0e846138c0d1886212460d8485038a478a253c2ad0a7a1a64253822d127a1a6429e869d282e1e52253c53d0a76067c3488a5f0e3a1abc3f986e30892048c84a8a5087931a6434e81db06fa0f2409d8ee887931a743488a0300522cbc1938be280f30df40f3807883573624552822d186101e634e869900f21534369837d06f6039442d81d314cd01e634c869d03b60df41bd869100f2129c52286990d3a1a440ed8f7f094e0df40de837b00f206ac1e4822d1401129e1be81bd06f61a6434e81db00f206ac6f7837d037a0dec34c869d03b601e40d583c9094e3dfc116897e894f1a7434c837d037a0dec0ed8079035637bc091837d06f61a6434e81db00f206f40d58def14790f2634886990e360f242388831175d0f2634c86910e364bb44188b088357076c0d58b0506662e8a0d5cf7f035628e41998a54835708b45688333165101e6072869d0d320afc1e48029094e01e40d58d6a80f301e483286d2894f1a741e481bd0d32129c6f78c2b1542234c6bc44a7837a0f24418831687931a4434c871b035706ac7e680d7202906ae7e686c521ed01e6222937b202901d62ad861302cd01c603a88a100e101d6196807080e7084c52f4071894e01cc038868310f60c9c4684071894e01c43564073894e01c482b807500e6233203ac4a700e21eac73486ab0cfe22e2039c4a700e2415c44540718f561fb4038856d105601d449c888f2552129c0148cd30efe4a9c47986630cc201cc03c8327126621fc4804079894e233443f889280e701e403991c680eb1fb41e486790fda1e8c03a80791d7214bc669888f11e2208c4898933234a06aa297c4a7005214ba1e4c7a300ea01e41e48837064e15a241bc7a3120e0c9c1e4482b894e1a9c49283270d4515b62b687ec90471fb419381230f4601d403c88cd234a227c453456da54e1e8c03a80791d7246841e48327120e15a68c08912879301d403c83c880e31fb43d1877f0f56129c03a807900e200a444792a7118a3ae48d08327079114be41b83351165116610589208793226c8c088a680e301c41998df080e31eac41192a70fda0f240388eb9064e129c3d1877f00ea01e403989072302244c29e85690a5e461c22c89008ad30c9c03c80750f46460448984a715c6067c3318661126621fc43c890080e31fb41e487a300e201d403c8eb911364604453882b15c6198c2b4856d132a3aaa415c07900ea1e8c44d9181114e14f43bf80730246461c4498459a392026421783a308b1208e437832710d10f26447882b11060f241948868879301c41e48bd711990f263f687eb1ffe1e8c3bf84a700e201d403c80731046048c8c391a511260f244534823910619dc571882290571fb444783270efe231419a882a918b19dc9d38ae31202462401d488b864e24ca253c4a71caa222c450c3251105223e48e832711651eae47a83271115129e253850d0f55129e25383170f56223c45383271225223e284850f063613f4447832711f9223e46287a50f3a22844478905113523f646287a50f3a241c48688fd120b153c7da8ed91171231603a807923023fdc4af489f91e6208e1958822894f))) (q (q (ReplayFast.packedGroup 6 0x41cc7e28357060603ec49043038d361754772853506060e6c9a640fb8d3619dc92685f90bfa18ac9a6936b01f650ca178c32b043b0cd459e413ba0ca0dfa092c76f236502ee33b83c880cb143c03284ad017604ec47184fd23ce142420b850f06361acc33385cb1e6a172448f84c1079e49b4092864f01b606bc10e8203061a131c7e640bb895a142420b850f06361acc33385cb1e6a172448f84c1079e49b409281af043a238c27e85b31dda193c05d820302a6454435882f11f6d131e45d8a0d1082284a260c01120d250142d690c2895b49a420bc5ab0826172c6b993d08827463c75041a5834a0fe21b6c3350f150dae1b58a2b18de27648de436b86d6276c6398e7519010dae97191a913be155c4f64313a50e048a160c0d31499092e59a822d14c107f619a89ec8383467449082190d5e1fcc3fa86e30f6e2f245c2909523b6395c15681bd0a9a0d64a0c41a9895a2e8a06cc60b0b3e0bb435785db249206a496083610fe6092c3e486e30e6a176497b846101b2105a069d2dd164102960cc828906da1cac05240bba022250c2e7401783fa4e9c0fe81c101a602ec33b86af0fea0c9c00b8c5d120631c4639832d18922f5c640879f06d5005e05d86af0fda0c9c0fe81c101a61e3c196801715ce0b0200bc6af0fda1e3c19383130cee1fd43db87f30dc6104c62f8c831fb6005c571860903622a0c72b85571921104e0b7867709824cd447c8412898305bc33b8909082701c41b5cae303610c4e329868119061fe451542c1991a326c99a8d9683fb070406980bb0d5e1fb43c782c1064e424c77b929d074e07f2160c1c101a602ec35787ed0f1e1fd419383351da23bdc94e8f0b105a072c8f181b10f3e2f5c7ea41fd9dee40b478541c18382269449090d30432319a0e0c921041602ec35787ed0e9e151c0fe8219274e434c08d85a90cee1a848ff81c10ce507f6069881c838319c416b8ee3098d034e0e080d3062a49a20e0c5a90b920e8c275892104324feca1381c101760c9c06992470cee434c41484af0dd20c546258c4d285a316a0e0c32d01770704a1381c10a06048c1b581fd0626070435086af0fea1edc209801d0776129472d80bb05824c32209c12306d602a40fe83130382248435787f50f6e130495d930d11f6104a260c5a90d5e1fd43db81c103fa0dac05481230d2a4c348ad841382464c542c9436b862607f42d481c112421a8410188ef16b6501448f86290d2a4c342c18fcd05fa1302189c3130152463c40e43138382140c0fe81c112421a8435787f50f6e048c189931506d62564986859286d7048c18993150d5e1fd43db85930b5207047cf812303fa1534986853909461bbc34a43138b52070449091b706263e7c850841322150c4e0e0812303fa248435086af0fea1edc4ac930d0b26122443341fd83821abc3f986e303fa2a0c3118609015218fc1898123078a4c52189c8bd038107f60fe937d015107f647d81c112421abc3f986e30626271c091836b03fa3a821b5cab9156a1dd451641fd84323c8c8ff84d08383070435381fd248e144205dc0a90246164c24480ba83fb07f49be80a90382048c0fe86a106d62df45bd8b3d06560c94087919f16a50dae09186af0fea1edc3f986e3002907f60e081230d5e1fb43c7852506d602a40fe897286d71fd43db87eb1ffe1fb43c785bf215e46f42ab8e5706d62dec809817b23c516fe5be922f26e5070635787ed0f1e07049eb85250fd63ffc3d185bf27ae2e745c686af0fda1e3c99c88ee8b7f161c94b8b8e8b0f157c97d91f31fe914965d491791735070610180a90d5e1fcc3718525269e182432082ad12424ebc750837f13aa0702292c353138d013e023804e87870f0c47742e5a0564c74172407180e241ba270c0710c4912ce038881a88d301c436e441780e23a1a1fdc0711edd0fe603886fe87e301c436b42bd80e21c22052c07101490a360388700847f01c43bd410180e20af207ec0710e8d03d680d803a81a703d403880fd0b5219dc35085d105da0fc41fa85eb1efe138402b90d31242480c48f8417144e27f486e8fcb1d0a12cc9ce8f9301a61494295828d12aa3f348468f3281fb16a435085ef10961cdc11f83f10b5217bc923867721a646cc48f8ae9095e161a07ac9210b524ed407e8e85047e16d492384050cee1a84869913f1ff2247c2758b7715d221f468e810101ea10dc4e08f331dea4e7486f82671e9e3b321e3cc5d10f2317a1d9c3c711850e7e98a9272870f0eb410987510cb2196c2e1926509790e164cd894486cb44f467e42dfa41e39ba166c1d921750a0e0a6841c84df2a1c1d48722843b1acc8c786670b96172448f9069043a437465583ce8027004c99f926880271ae40098691050609bc30e8be503764af20d9c1b3036a3cda141c5bb113909be35c801326561ae4381801284d3398c4a6420d99da2eb2009c50900b2004c5d88d5314be084c27e82df1ac5004e10685091536254c348805900261434550420d80b214241068c8504260b7c4a9869100b2004c28684fd1abd08364a9869100b22e3c009850d0245016602c81c902ca463c0e8c111273107265d88327194d06be30e83f882cb4a0493e40e1985a35fc4698aa280b3254c0b280e100b105de05680af03a103860d780e102ee0cb462741af81c206bc193891519462f5c01441af835e) (ReplayFast.packedGroup 6 0x19dc030869120ca2a0c8d992bd2626129c01e406183ce01840d785ab00161c6c32689210b9210c484c906515b101860f1800b00c2425c0d681cf0e3901860f380612366434c8cd88e5088a1b4c4b7843303b2141c2a5406183ce19dc03087071e9214ba030c3e90cee1adc68f83c12401002e036800b0012018c030919b039614fc03e8353237219dc2d5913f11d20e44172812480fb002c05d8009233615040e5918f00c20dfc16286bd072244fa036c1e70011018e285800980c613ec004406380c6141c004c00900162484808907f27dd018e03184590015018e03e800900c6060c00580bb231e01841b486af0fda1fcc3fa874f0f1e1cf437187b7064e00ec0369275066a020407681c7194d020601d8081001602ec8c78f0b19364e9c00a8c7281db20c48c28727130501b65f38bdd17b629945ef8681106246144c1849d0a9e20ec0368257032a0354076847f055e11a203ec0bb231e060c98886ad0fea1edc3f986e30fda1e8c3c7812301520204030801500fa043c4d98b41167e2d0c2b9806c821f018405d8123231e02a4040818326221ab43f986e30fea1edc00a807d06d23bdc1958f0b26be26fa03ec00b00c20da40b793a716fa2dec985810e801302ec8c7807d00120b1409d86bd0a3d0636638832716f504ee490800a8013002c49080bb001648a403e83570102466c0308009027616ac0c6854b07ee035a0c6c00b0b56060c05d80092452020433b8061078a04e401e912b04ea3b2209dc00b01764e9c004807d2452020403085ab027225bc0468ec8827318c421492c921910026040807d017648a400585ab06aa078c83280090d9901f6040800b0d9e04ec04086d1028e002c8cd80610d4e01f4732858506fa06d40a58139098606341de892105aa2b9209cd13f001501f605d82c5057e020436786d103062b547658c3300fa21c409c894a8103002c33385c9001602ec8c786670b96020416286bd00c207141da83bd24550716005869b23361a9c0c64081801602ec333919b00c2020413e85c908a20e420c6c4c30a21020600580bb0cce172c03080810bfe09d410c919b0b921a94226818d038a130c2a541c583b2444a0c6c00b0176199c34c85cb00c202042ff92090b92466c2268e810672086435283a3083e1a6c33d81830d72055491c8eb92056101402c8317230a06a435690430fd6304454c93531905060e00590d317ad02ee00580bb274e269205dc0bb12c6002a0a2c5a90d0644742e440bb80c2002c4908d1f20d248aa055c2cd02a50206363813b001501b68f192050289002e00580bb005201b41ab81cf01024914421900b036a197c3684081801601b40e7835715aa267c055808100c225f48c98183000e1af417b92d7024e0bdc9b181ff0d2e00fc891406d817600a4036924481cf063491d819081af18cc53389671301023e6bb8865277901b600581d900d901e634d837700f101b6036800b00c222741bf837d132a035c0a3865f2016060c003808f05ee039c2f38126828f4c0436840e7a00206240a3912280db002c0ec800b01ce024c04c889d00da018404785b90389060e13b800681cf002c03081830a92039c0c4800705ee01240ff41e198f20c9c5c141c588520092073c00b00c2060c2a48889011f000c003406d801626544b7808d01ce002c030803900da163400340818016018477f81e10102023c7288571132a380c1bf408f83c2150c313408180163bfc030897d038a02041aa92911ca2023c91e4081801625f40e280810a8647a436741c583c2150c77f8357133e3614907408183c2020477f8e510ae21b2c061808f0c0d02ee02f800b801613ec005856d0a16334c1a98061076e0c5416882de8017002c541856c801702ec0e2800b0f9a41fc17b92571a22448a005c1c50d4e002c1a5915b04460ddc71590030a22227400d90830bc22652111c00b24522f5c05d822323fa11dc1eb925721e61a6c22986b50731088e0e2834b029e006a0e2c1c5001618c411187cd061a3ca44ca430d86fe0d4c2b642238c62002c0e2808122b622744ca80c306fe0fdc3a1809106a61b1c2fe828108aa4b4c7a2873e838b002c05d80610d4e02ac1ab8ad523fa088c0e2915b0a2107163e685b90e0a0714110422386b615b2040c29f25a1002e00580291355002e0058bd6803b427c9a4401b80624cda005c01b0016007403d808104461f3422a8eb707a502ee734856c80c302ec18682d1017600a40308ab0861b01844d242f18a0e19248ac41c5809a448a030c0610afa15ec05d805f00520714922889d1329071603080bb00be00a40ec853d0af60dfc1c0813912de4914231808d028e039a074cf2523d2299c4b786ce80c3071407480ab00c202ec0e282f101d225f4181c1dd01563b744ca808d14320d62074c2f11dba25bc4ae86d30cd203a453342f1886613646e141c59eee00a405d8ab081f700a492240bb835e02ec181892101f6071434c83470c6e23bc7269360838b0c0c07d885b061a053c17881c506fe1b446e1857d13290bc6181885b033e466c1868141029646848ce86af12423c043fa87b70fe61b8c2d5821b04320e6c7b8801505e20eba1cdc6c70bfe1c2c2919408861b03ec186835506ae0e6c3638707132a14544b7439b9b862fe44ca8514861b07145424303862a017c4d289e3279103ee33b93db09f6)) (q (ReplayFast.packedGroup 6 0x16c098816102ee436c26a4177a2d227e41174161827e016a098c01920f204c40b080bf247e06ec11784fb040d05860a8805a82b738f46de817701d9016e0ad80190cee19d402d816106d20b0c1658f89151e087c6de93eb1c1e00b449f820f005238ac52d920b1bfa0cd46e79110830719dc5e08b2f14b62f1c5198b4682ef409c87d840d1c65058602d815b003219dc33a821f063a25447bf8e01049a439a02dc0190cca056c41c829d19260c5486c8677043e04cc176814b1c2e36f46f18e0f1bb237ac075805a82b7056c14d8243001e008c27d86770cf203b41e98e331b7a285c2048e3682b7124c071800f09f601ba09dcde5093e376a087c25f27ce09f2076c13b01da4db4076810f22de3a62087c10f0492058419f810f1802056c0bb810f071a043c6918d2f01da19d44798d1b1a1a4dc419c926d0c3207d20bbc50901d905860878c0102b603b40328161021e34bc344838d01da365c0878d231a5e19d447993711a360ce46f3926d0b790586087824882b7043c0ad816118d22dca0b0c0ed05520d2a0adc4fd01d904962e881e4821f049408790cc824b04946cb80ed0cea056c0b0929d11e649b45b6839f11cd058694e80ed02b6049433a88f324da0c9c6cb8c632036239a0adc1250276365c18280b682771434076412590ce043c076867500ca049474c8427058e000c17b929d11e6402c0ff8045009234940e781dd0c42192a092c64310ce174474c80ed00ca0b1c76982691ee9043e74c80ed0696043c07686430ba2264c18d84cb1efd043e8698a3a81db3a6494e80ed0a863ef4571919b067e2c8c01440ed9d32219c0878fbd01da19f494e8369231e365c092833f0b564e9c9fd80070d5608643fa87b70276048c5b4807917f6164c0838b6c82774a740b78327036223e44da8c5c824b219c076918f1b2e3ef401480d90d5e1fb43d1878f021e219c94e8125064e0f1c62f851d155a318a092cfbd021e219c076867d253a048c5b48b731c9e16c45b38bfb155a2db2087c867253a13c45158fbd01da19f4092889102461fbc2ab810f20620ce418f8def230a06f474c8b6d232605841cf4125864e00ec087d29d09e228ac7de80ed0cfa1fbc2ab9031067237bc0de8e992326435c07a40ed9d323ef400590cc80f30e7c0914067a7f619dc00a869d124208644619405156d005602c801500ce22640d7800b01750056005801511f6002c7ed8015001645c49348adb1c690056005807d001601e418980090d5e1fd43db87f30dc6002c00a92b6817745c4059cfdb0f8601f619b835080f30164033921700f2002c02c854311621ada03cc35b033e05dc419406d82a200c202cc00b1d41002632f800900b2002c45a4067801649a202cc0090cbe2b8c0ad400980da002402c93c3065a01b4004869100b219ec35687f50f6e1fb43d1869d27864ef4050869b171a2e4c0d786a300ce2dec03c8b8f0a9e3fdca08875d083e26ec5b485491cd5019e3f986e30eea294a02cc69d00da028400486990d3619ec35c8067017618ec35687f30fea1b8c3db807d01da048c5e08ba116ba2e0c62290951cae476c0598609055a0acc2a6854f037a3dcc02c8479158503b603680090d3a028403e92ab00da1a74050807d066a02ec33d86ad00ce03b4193932d0fd61d5c16c884d065a26d2076c009065a336a03ec67b00da002405d86ad00ce1a6c03e812306a21fd43db8e5723b6066c24287f30dc61fb43c7877f188a4254304846d0516035471d91b3110e2d5c20f828d23c6461c575934280fb019c036867b001202ec35687ed0f1e1a6c03e89210416126490284b719d20cb49b98cd681771a7403680a10176002405481af09c502ee036869d01420cb40048291001206bc949407d92c212e2033c69d00da002403c80a10d3619ec03e86ad0fda1e3c3d180bb1ac212e41d180ed19d6019c4f840ed8d3a01b40508009041902ee33d806d0d5a1fb43c780790d3644fc1d190c5205a2e7419a93a7141501f6036869d001201e434d867b0d5a1fb43c7905f074644fc05092aa80f3199c33487650d8a46ba036c69100da01e4351844f0d221a7434c871b04963bb47bf88a5063901e6348869d0d321c6c036824b14c22e6434d8ba70246199c03c8ac9056201f45c480bb0f4a1f6432086090eca17fc4558bb281772984158871b0f721cec32a825308b22f1203ec2b104ba4e045e287d70fb21e3c39d902d04a60e8c10585ce80f31a440368a610d321c6c0918b990d362e9c34e8b350cf62d3403c8bc500fa2e24242815b23422ecc2a78081a356395c18f87b30eb6223203ec69100da19ec34c871b0d3a2cd434d8ba7173201e40408bc480f32d3416e84990b3e097432e8b8915b61c72036c30502b601b405d807900fa46843488f070d221a6438d869b0d723cec07682db00b103b624286910cce153c97f92b12012107c15685ff0d8e49e205dc06d01034e9c0ad407d8d224a2203cc0790d22368203cc1af00db01b434887ba80db01e403686910d321c6c42c807d09324a2203ec6910d363cea03cc6910d3a280a036c691273d018e1938c8a80c32a4c321403d807a078c02e86370ad500f601e8061029e018c1a98e5900161c6c5018f7f045a4e7c125406380160dec031807913c60dd2031c21f03a901864718061035a216c0f18a6680c341141b9926e807b) (q (ReplayFast.packedGroup 6 0x19dc330867927ce00bc06280c909aa030c06f8073002a02d4934803704ce013c06681271bb238f40ce8132819b1ad4781845a809f00cc33c801501ca037c934850b226e0314750827f04c21ad4073804f031d02d601986610cbe199400c830f0c8e03344288403025a18140119037061501ce094802f8a1600cc35a86770cbe19d43318169005e00640fb88cf043e24fc03981d31bea13bc2c48dff10a20e8477c8e0b0a6616447064073862a01041628995016a4492017c16906d2101433b8675164601cc5e28419082a38ac6de8e3306e20ddc0178e2d1bfa066419a886080e705a418b86b50cea03a435180731c56383c19a83770296036c51440e982d204c433a80e914c2105419a8e3d1346121430b8a9481d304c416280330d6a197c33a8e2b06e20ddc7168171166a2d341a18bd3028e057407441719c561ad433a82131c1e1c7406d814b032105a60b4816d8cf2005433b8e2b06e20c5471683dd179505a61b4840502d238ac1b883771c5a37f40cc8419082a36f474f8e3282d319e400a80330d6a198c71583771bfa052c7988abb08ea14cc2c1852902e237ca0aec19306d2197c35c896f12ba1b3c71681b9036a04b40accdeb1be6385c8678293069904ce6de809d1bb104a633a85e8819327e44de40a18cc23de202dc6610cbe1994331843321d1012e33b8675143d00ce0198b230095010633b8675043e07a2019c05b006619847c48041241e4c0c0508e7309aa0a7c9c940a1808219dc10f804b09ee13ec0768e2b204e383c1bb84df1e622852020c4fb0142012c162805b006619dc33a80ed1c560ddc27b8e3d0c9a03240208dbd09be3c747988e0f1552048c1098d8c80831ad402040c981da198432f81288143012c01480a1000e13ec06441298be6124481340c9809619dc715837701da13dc0a88279204e1b5426f8f308143012c01480a100b600cc15686770cc241ac9c9860906c203245978343168d03260148677064e4be465c40a180963e240508033057e0b1409480c9005219dc69941298cbe3422064c67511a90286025805b0cee19d410f80a1127e38041b88377163a19dc10f8675127e37d4907804b1f121ad432f8fc502da037c6e380e70dea26b40b98dec814319dc33c801500524b7a02dc03309f60e4a025c05b0096033400c89bd2426031414e84d51b8a1d9c064405b8066197c427867500960c7471080cd003226f490980c50cee198433c93e709aa37140ae82050ece0284279805a819b031433a831d0cee19e410f8e01127e056410a8015271e083c1a08e208097012c062d04f13a5012e332804b053a0a6c41c404b818a006482093ed27c2135427b84fb0096436435a814b03ae26a2025c0ed0cee087c33c8df71c4e36cc700840d0816070c7118e250e1a0f341c7804a818b26c4176803309920b4c6e28835018a032427d80ed1bfa38f48138e2b0bd60bfc1808e411c5a37ac232829707f5032627d805b8cee49a4133867901da38f46ec8dbd081a3c7471993eb159a3eca019c1291c560ddc6fe83711c5a066433a80cd0e36016c330813104ce0afc09980bf15aa403c3f08db51c82483477581951c2e376470780570bae00cc0648e37072e05a430686131b3d05a614b80bf09921dcc15e84390f5a10dc28985790aca38fa099c129019a04c415f82671c560ddc6fe83711c5a066402d8f890d6a198432f899508ba051c3f08d59241a3bac0ca8e171bb2039c7078057052600cc0648169051a37cc37c8173010904c633b8675129104a602d8f890992197c4de88b11c560bb40998deb0262237c6fe8197025240943788177053e20d46e2815b1b7a376420288ca82ef0bb4264865f1c821b3c3668dd105fe3b2c70b8e3d018a0a5423283fa8263016c45889d30cc2199411d90c71071033602d80cd026219e40bb806380c62e520bbc679002a19849f387e102ee1ad471a83a31dd6116a0bbc679002a204c33e8e4f02c32e141938c7a8263016c0668679002a0ab433b86610cc6366c6ab8d990d5e1fcc37184f71b122fec84a8d7f0b363502066c1310cc219e400a805b27ce1f840b085fd1c82483470b85d71c6e0f5c33c80150bfa39042eb8e37052a19dc0668177045a19dc0cf860b1555067e33b8aae82ef30f43058c3a819b38f420282ed1dd6376406681951c1e05dc20c8dbc832b19dc3f4417783de09348a3915c82c319dc33c801500b604c433f866109920ab41b38db51c7217fc22e860908ee38f41178e3707120584354876d0fda1fcc3be878f0dc6109430a90c519fd04c63308679002a016c9f387e1099204c4720863923f211dc2398e3d08ba08bc71b8e39071205843b6877d084610f47758dd882c338dc233813f204d04c62cf86610cf2005402d93e70fc23e2415686b5026248c43f687f30f7a1b8c0b081770c1641645cd8d3507460ccc22d8273160105de33c86750d460ccc57f827100e6383a0b0c679129e03b427993bd212a4b12098c67f1c9e47ac33086090bfe19fc33c801527ce1f8415686b50f7a04c4133827304e237647078033241a385c02b82950bae38dc23780730c1624c482c880d0746064c22d84d527d62a5a039c67500e61a8a098c78f0f7a198433c80150d6a19d409886a306662c6c57d905715662c2c5fd833b1622142c07641318cf2005433b860b041e479202dc6612236) (ReplayFast.packedGroup 6 0x1fec5c1404b8b5636dc076913f17da4cda01fc43326f500e62d780dc806f03b40a2911d1a7d004e0b280ab007200fc04a803701da012c28484fd26e24ef46a58339009e120409e801312a5012e03580b5007e13f454f8037007e4dc418d84fd0072025407683a7096a02ac21c805b266a1e4c3c787770f62012c31d84830fee03148158ed9036e35e49c88f131cae133c7df404b815600e404a80ed00961944550404b807e254c0e48013009501ae0558039007e00dc02d809501da30ac27e81d90636307c1c093350ca20ab43c9878f12a61b8c3d88013225a01aa05ac0b5007e016c27e831b1db204940d440b58072025407683a7096a10e401f803700b64cd43c981d906361b8c1c082ad016a0f3406282c71db2087c0ed80e1077e3d92062c0ab007202540768fb90902120c6bd40b5807200fc02d809501da019476c81db1efe08b47338d82807300dc062890b274e02d401f803700b6004c0ec831b26e21d3401c8a770302210a065c81901d9031601f803703b20c6c69c926d02222dfa055c50d007d0256287803e80b74db401fc05b007e49fa02dc325065a2d0a01fc01900b600dc80593d9018a00a42dd8037000e291c0228049007e076418a80aa80b700649ec80c50b7600dc5718095274a016a064d069018f16ac50e89c0818b02d40e880c527b200dc9d3800b12a64ebc82b87f30dc6031c1938c75007631149b9860b074623bc65240c78fe61b8c01b93a712a6048c5bf848526e64bdc1d188ef175d03168c781c8817324dc22540b599460c9c5d640a181aa03f204ed2ad23b23d52044c48301d9021e00c900280e70eac076406b985a019461740698d42217c66086090c5e059c2a68ec510e63ff202dcabf012a2eb2027c50f01da14249de84fd063614246a78d4b00ca3b646a98d51267e1d8c4a9404b80ca2a8a020c5df0bba1aec6ef4037806e0c9c933403793c20cd45a140338b6218b4390845f0c0100663bc8018805b508c8bd8086803300b400c864e805f246460a402d8032387c0208037005e00cc0168dbd1c7a00647bd8f1d003219dc10f905303da174403586eb210208cc70b40418066016c6de824f1c2d00de00c8677006e087c0fd90df04ce45dc02680411c3a36c46e6804b1c350106020803703f645dc0268677043e099c86f80331b7a093c70a8dc91c26012e220840d0139010601b90df03f645dc0268049004e19dc10f82670066006402080cb1b7a1ad422d86770cf2012c70a8dd51c620a1c40a840500d2031c37986df08f9012e71984950dda1be48b08dd88083006470e8db11b9a386c3c38494806f006470f802d9b7a00cc70b802f00664fac707802d0ba23c4439990810df21bac3988405204e38f402084950e7100be01980191b7a387c71e8e171ef60a1c1278a5f0c7a39040ad8405005e17f471c80371c1e12848ae82ed0de622c436f836904da0ae201bc677043e437c1338dd912ca43443e9402f9c7a006470f824f050e3dec70c802f03e600dc105804b009e0bb4118404f8cea298400c8e1f11620da41938284809738640f9802f0032387c33c80150d5e1fac3e8874120e21d5c96082ed065a060a01bc02f0032387c33b86751c1e09ec10b893f094249a417680288067006433b8675044e00dc9068dbd1c3e38f401780331c1e09ec128893f1486290451f863d14fd00ce00c867703f200ca017c67704ce087c01740379b7a00dc813804b00b619dc934821f0ba219e496586091c7a38dc0988e0f08c200540038251005a083c21c82fb15ba123a01bc05b0cee17ac6de8e3d1c82014c31e8a5f04a238ac7078f1d009e263c83a80371c66376471680731bd5012e6de804b1c6d01ce22081a309c1012e02d85d1003238f481380ed083a013c1408e0f01f200b40258e3921fe43c202dc0191c3d013e02682088097094405c40419c1e006470f86770cea0a046ec9269127e25f421c8088806f006433b81f906020804019d053043d00663f380330032010480f86b5009600dc751404b80660064020901f0cee19d433c83cd0a22163c71c8e3d087638ca020ce37003203b42058e3c806f1c7c229402f9c3209ac70740199f12101401b801901c6039406f802f11620bb402082670095010633b8675043e24fc0208dab1bea052c0a0813a80971ad46de8dfd1bb238ac3f2814b02f22aea017c2c5026100660398037005e101401986610cbe2c8c00c80bf014238fc02d850b0096035c09c40198262099c71b866127ce00cc32f8995009e00642e885f320d6080485a8e0f1c3207b405a82a31c5a0a3c190825b1be61d140da91e7211e38fc1f58dea816b19dc33a8cbb169a084c53c40198262006433a871b048e403c70b85d71c81013e0c983690cbe1ae44b78e910da238b412381b50372056201bc037009e2c8c039c0c50cc24f9c06181f705a5013e01b802f0a16013c0b688b0809f00cc02783a30cf2005401986b50cc2107414181511bee389c2c893e71c5202844a3831906fa0312027c679002a30a41ee86ad0fda1e3c02780730cee0f744cb8f4080e719e400a8c290cee0f7435687eb1ffe35346ad8c151eaa322201bc679002a00bc202803301c6039406f850b226e10741d18036809f19e433b93bd205a359a01bc6790d5e38dc6de8dd91c7a3cc43f688cb277a1e3c375902d0ed60e2a017c4050066))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec4f3800680a3006c3e6820b0d5e1fb43fa87b70f4600d427880511272004c0318b3d13b632046398c410abe23c405c904c80c7004c35787ed0f4600d4278801b064e2e2c5be854513710146028801b00164ba2028c01b069d00d606a801b0b761abc3f687bd0f1e00d40318051012e1f0495693f705d205e45a0409780a2021600d807c80ff06847fa405180c600d400d87c300a2016c10e89da80a300d4028801b00c61abc3f687bd002a1f0c63e8c8101b231ec03f820b0b8a0ec42e085a10b46195c2d888ff0f1e16ec01d8bfb0976004c59e9223021214f41f8831503b21ccc90f8195220a3dfa03fc01b000d018e01a87c3033e018c1b48051002a01fc01a86af003616ec3538085064e0cac4dc86a300b6036418b8b85202616c45be8bfb0026001c17b853d023a35640498cd1243e043c1794085802a006c1938b8a80c700d400d85bb00c6208419281792381018e00d91cc806b00d400d818c806b018c77b816f00a21abc3f58fff0fe61b8c3f6877f002a067c13392c500b64ef42428c45212a182414580971736225c59f867d0c1e45d420f91870886111c01a80850dee08fc1a2855d0ffd025e35787f30dc60144962819f1dee3f6c02d93bd188a425414582ad0c1212141b4806302de00543fa87b70eee1fb43bf87bd04ce0c9c648867d07da45d420f91870886111c0418035010a0a043f886fb0416390c39a85a3032a1f944fd406380c6014400a92c501b205fa028c01b0166006c0038051033e0b1c4f78ef680a3082c0cf801b0d5e1fb4a0e83ad0f7a2ccc8f28160803716ec0cf817100361abc3f6820b283a0e8c04b8003188204140b18050812f05cc4c580970441014604382c90036082c0b881af01da1abc3f6941d07563a840058ef309e203942c183151f99006e028801b033e03cc00d8ea08123115c243845280a3006c0cf8ea10bea01441308113022e24ea00dc19f231e06bc0cf817105921abc3f986e3012203b421c8267062a3d9c01882130452297c139841115124dac00d4091835e002c0cf842706d20b24133828104f60244731825f04c20c5438c8f671f363a1406188d70c5a0a1c8e28f7e835f142c062801322b602d40b886af002a1fb43de8449074a3bcc7958e430b3a2fea09cc4ed027105c605a81711d4105ce1308caa82e302d4164819f010e048c00584270d5e1fcc37181710152225406c94190b6205cc05890a501da182493b417380262fec8ad8ef682e30b240cf8087024615bc8ad801302e205cc19c832282e3048c00586af0fda1e8c3c78b9b035a0cec0b841ad93962d3c2ac8ba882e71abc3f58fff06c2416c830860902e5067e93485bb12fa02d44d2419d8276004a0cac6af0fda1ef48f287f30dc61cf4176823504720abc080864083270c9c05441858a5a004a0c1c2ed046e0eb40c0c2ed067a337207ac32701e905e627880ba82ef26645a341738856004a0b8c4fb01d905b61d380ec82030a2c14a8252803b0d2406881008033006400e4169803207aa0b2c01924a9057600c85f682b700645084159803221aa077c01901dd055e00c8828828f00648af413d80323df209dc01911e504e600c8d1c8267006468a413180323402096c0190e7d04a600c8184824b00647f8412180320c4208fc0192459047600c89288233006468c411180324a8207ec019204103ee00c867281f300ec6188f4b1b1d038e28c92ef0b29037600c866d07bd035e01880ed266e037410580df01f2038c3f6874f0fd61d5c06b833501f649d47ed8105242a079c0a98339023e1b0207dc01901be2b8c4e740d787b21a9c06f804b002a03e407187f50f6e1fcc3e487ed0e9e037410580d701da4ef428884e709ba03f419a80fa81fb196416b82d907ca306460e85d9182d03ee1758fdb020a054c0de81d90b2e122450340f981ae16ac06f80ed01f2247c1d180e100264cdc00c9049223903e646c80ec81d31dc490240e780321ada06fc0190e22037a072c36d098d038e00a9057115e1aaa070c4c52189037649080d68097035c35380e101ba463c1c9831d0062012a06ec39301ae038406e80e50c12005498b913f0746080c8ce86ad00261fb43f5878f1ffe038a072c5ab123e2e4449040e3802a43149de89912705038606b80dd002a248406f804d079e41a4045841281bf44fc06b40dda166035c8c78d691d41036e2d58dcb10da004a06bc04f01ab00641ee8ae30241013e0279170819b415c08e40b98ae6055a055cd6f012b3a3c64b404f81f6013c07680ab012a0334005802922ca00a41338369066a415c3fa87b70fda1dfc3a787cd0416274450d89ff24ea120497191170aba155c50784f1140a24d408680b8819b03b402780ab012a00a436a800b0052459482b87f50f6e1fac7ff833513a2031400991cb281e4efc0de833923262882062c019209102560278029012a02ac05a80070052002c06281d905ee03b42a384f102324b5c178921f0b06277473183d113c9031605590570fda1e3c05a8019079a076400380290d4e03b403688d9084214440a584df09ca13744f29021044201143c480130aa634ec3fd93bc816b006480540ab80322b8c2b640958016344a027c00b00522f1c07690570fda1e3c027856c80d7006416392af00d5013e00c86b71d7223cc2a4804f172501ae479801280b70064571404f8026) (ReplayFast.packedGroup 6 0x51c0198037003634cc0a380390aae0c5a01cc01b1e8100de00d8017000e4a5401b80390ffe1aac3fa87b7008a01241a18e571811012600d8e5718f1011665c8343187500e6003801700361d843ff4037803636746a18d8f090a40c2019c00b002e006c003804f0b621a7c25483f50bda03ea005c0170036001c02785b10b7200cc9918013002e006400d8007252a002c65e8d6f0d5612741958a2300b6023a005c01b002e001c94a80130b62002c06c855f0d56059c3f686090f4601fa005c013006e005c00d801900b6277404a805b002600dc00d8017000e4a5400c85b1093a002c01d83950d55002e1a1800a806f006c00b8007252a16c45f18c230d561274195839513a2016c61840338b620804120862f0c01002e00d80130016277405580cd093a023a005c01b107a30f2003c01b002e00e40038017016a0352003c0170036491400b801b0122002c17182e10ce21abc35080170b62006c18b8019156205bc00f8369000e03bc110804d008a25e4019832718f2246c4da8cb880671fd43db801b17262f1c5c18bc317f6476c8f88012803f005c04b4019802e0282005c01700322894187800b0a16005c8ad80150036006401986af0fd63ffc3f986e30b6200a400f87650c1201244088d6d26422c0c586401fa2b6005400c80330b621a8407d84970d5e1fb43d180170036004c00f89dd0a2e107c132400b8c5a16c488d801900661a8407d80ed0262018c0349135006e49a400585b50b060ecc7f581511f9901a6019919100c718b401986a10262006444080190d5e1fcc37186a1002e00a400d926900163304034860900932c5c9a58d9c8033006c00b80190073016c5584019802e006401c8049062e00cc00b801b00c6155c7a04063802a005c05c40498032005c35785b10d4203ec24b80330072005400d808f0962018c29585210092024630d918b22e1012618b801b0fea1edc3f58fff0b2a06f402488110c123aa438580431561018e3fa87b70fd63ffc00d8062811f1fd43db87eb1ffe1fb43d1801b0026277428b841f00c725cc8ba86091022363c024cd431cae367201cc5b10d4203ec00d806315610066019801722b6006201bc01700361b944ee40198b621a8407d84970d5e1fd43db87ed0f46006c00a80d50a92026400c803700262774047901901c500de00c885f0b6205cc2178139012100ce01980370b62047c0098853002a049435080fb092e1abc3f6878f002e006c01c80490a9202646be8105062e412c1ca8d5a809300543f58fff0fda1e8c00d8048814b16c488d80ad017a097c2464039806616c4350900501f500de2d8801710a6006c08f86a101f6125c01b803900b626aa01cc01b26f100de2d88013002a1abc00b801b072a4b7a019c033006e16c408f801310a6005435080fb092e1abc3f58fff0fda1e8c00b801b10be16e4099803900930e0c30f8316807316c41ce8125012600e400391fb00924f3a01cc017017500de02d801701a900ce5128017a1a600cc00b83c323861a842d88921227e247c1e580370b8e0ee411e8168806f1a8401b812105fa0512019c0a501be040c01c85b10d4e247c01981450a2100ce05280330c12040c07686af0fe61b8c23593a71e0249dc7b84103814a25d401c85b10206037c9d781e7023644fc1d180150052072c07388e91fa614dc1bf91b32256004c19c906d0c12437c070894106c2136c504411b839623a40df41038d4e0c7401480a5007211ac076913f0062408c27b89bd0f0a4cda052c975023623bc01c80a50c1217c41f98f02814b11ac4ba9427023623bc1d1801518521ab43f6878f014a02a419393c519190296a13801512ea046c61486ad0fe61b8c86985b102e231ac10c88ef007200a431f8641055a0adc0b182ad0052105420d814f0282052c45b85f1130e25ec26981031e1a0c243178461215a05ec0528f9c82e3509c00a846b12ea046c61488ef074616c448f84eb248e101401c802921ba0fa44e086090d5a1fcc371817106d205e49a884150836063432082ad0ad1063661486ad0fe61b8c31f814f0282052c786886312f6134c18489f7057605ec23080a506c204ec4d74179802a30a435687ed0f1e02a49088333160d05c601486a7059e0c740b1c41b2045046e93181f90ebd046649e9418822f2b3c57e410f997e01c463d40e5832632e206cc01b0aaa283a06ac01b156102e600d8bc70036344a059c01b248902860058097803645c2035d0570fea1edc3f687a30f1e23b2014c01b012e369404b8449274e35a400a8029012e028452f86af0fd63ffc193806b14f5028600a8029012e1abc3f987f50dc61edc193884714de29ec1998c45212a476c72b855b0aba184419680a0812f02cc04b8d69253502ce00d8a5a812f006c52d9299002a00a4531899d20ae1fd43db8097124229440598a5f090a395c518903d0a9a086410d818f002502ce00a8a630052415c3f58fff25322674035ca6b00d628c204bd299274e2672042cda3002500a601481231496016c4c64029864e112402d803a803700a400d8ea080c7128c252866d145e046a01ac27b13ea09fa014ceb90069006e00d8035000e00a435787ed0f7a082c2e283a900a3141c0764029810a067c0288029006a002c00d84270236018c08c800704164b040b04063806a01440cf801b010a002c213811b0a8e)) (q (ReplayFast.packedGroup 6 0x7602d8000802f002c00093af002e1abc3f6878f0032002c2d5800121a60054353801d0d46022c2e48b7718da0e8c862812f0025007600c800b002e1abc3f6800112421e3c10c85ab21a60054193801b198e022c2e48b7718da0e8c0ac812f0255006e00b86af0fda006400580011242082c18b80e9020a08642d593fb21a600545fd8013039a063c2a6803f02ce162c30493cd0239005e00580010032006c1b493af231e007c00c800b0152001c00a93171242082c13380290d5e48843f9873d064e32fc663892300762f9c03a822d263e005c12a82890039007e005801b00024ebc1b48007002a4c5c9d38921041605bc01486ab006e27ec029804b003e048c4da8b25171637e459e401f8036001c00a931700521aac0058001274e2484105803713f6014c02587f30e7a094c15780d10fd61d5c7ff86e30fda1d3c9d7836902de0c9c01d801f263e0b6493a82f9136a04240d18c8100ea4cf41fc404b8fea1edc3f986e30032002c8c78001275e0da49d3816f000e00e4193810f007500de0038015262e00a435587f30dc6002c00d8001275e0da49d3816f00ae00dc0b08039064e26d401d40398032002c8c78001275e16ac00a8007179a048c5fd81c1002500de116801f064e2cdc01c8b24803f2fac01d8f9717b1006e00c800b0002248401486a727a20c74138801b003e012c6d492b6803f00a40038019001616ac000892108621a9c18e93d104e2058c2e4401b801616ac003892108621a9c18e8f7f0052006c116932f01a5006e00386a7063a00541af81f11f61002e00c8097231e002c00d80e48017000402d8015000e1abc3f986e30c76006c00f8d33006e01341938cb7001600ea026c1231f2e2f0201bc01b03c1007e05a80008033006c9228001002a159c9d7800700321abc3f687a31242077c009854906ba107c00f9317005200dc8c0815519a243741f48609009a4d44027832708e24454565404f80764454578404d8d4e000400a85670a7500de00c915b0bc500660008015275e001c35787f30dc6007c98b802900320ca401d803727024d4463d860b190100de00080150ace4afa00cc001002a159c00f80070052006456b8b1b16322bb200cc00124d24ebc00a86af06d205bc00c8afd162621dc4da4019800249a49d780070d5e1fcc371836902de00645878af910ea26d200cc60b006e006456f4037803e00540148117188a2b4a00fc0150002007c2b380b2803f006c9228001016a24840648015000e24841ae801f0866000486e83e912d60aac80786e124d1007e00080110276031a00ac0011d720052000c05901aa16ac86989a5009a037c033804f000200dc02c804d0d5e0c9c3fa87b70fe61b8c4d284f101da035400f89ed13b63b7c40f8203231e06c41b589d6809f0004003893c809b0004003804d00c624f2026c0590096013427b804e80c7016401b80d5000226940038063009a013c89f82590746004c0708ef680c71abc19387f50f6e1fcc3bb801501da080c8c781b1227e424c0fe83a3008a3fcc1b591c080b3269420989a5000e035402684ff002a00dc3e68001100e09c40ba8ed1127a3dc491a833921f1013e003801500020c9c0ba893d066a3dc40a3909b2491013601b800100521abc3f986e3064e00ec19a882713b627a4024c775136900de06a85ab1b6e03540e580d5078a00544d280070d5e1fb43c78037231e036c77b403781aa44fc49089a51aca4fec86980490b8e00da024c0010d4e0c7406b403781aa0f148c8401f866a000600d8ab10002269400386a71d42463c3518049238600dc00f8b710d5e1fcc37194190c163b7c62280ed09e6048a024c05902ea012475089a500b2463c02681470246001c35386a30d5e1fd43db87eb1ffe3c2c2ab933d1cae2e12026c6af0fd63ffc3f687a3002605d42c38f0a80931a9c4d28ea1231e1a8c2d580590d5e1fb43d1800725e6372c04380130f16048c0d68bfb24922e52022c921227e359410193fb21a61a9c8e184f101ba171c63686a5223a205c422826280832e145c58b3d27622d4a01bd0d3060d0006000801f80b205d2000c007003e1f344cd820b234e269401486a7006e010400980450f2a2cf45a48b1f1efe48c400b831d0fda1fcc3f5918f0f461cf43e486e31ffe1d5c351858704aa492415b82af1dbe0002022c007008a00a2020c00700520104022d417133233ca020c9a5000e007c3e6899b00521a9c3ca8b3d16923dfc918831d0fe6463c3718135028e00e67cb80b6806f001c014801b178205dc597401f800e00a400d915b002a007c01b8bc1165e05dc5e34037a2b6005400385ab2122012c6e5401f8026007c0e58013003e16ac8ad8015000e048c01b89c5139626ec5fd9230806f048c00389a50026007c9ac915b002a00a43538037166e2f345cd822d24623dfc3f6831d0f1e463c06d4037802601ac019c00700522c9c59f89991729007e00d89c322b600545c98087178e01ac0914019988a00ea000c5610082158c0004017845a42fc918400b99723e5c63c40078036005c9228017000e006c02784fb002e006c00c8007009e002c8ad8087019a00cc3f58fff01f21fb43d1801f002611ec20f917510ba18240b38cbd1ade1564511401f90be007a019c01700360064003804f0016021c42f89dd003f2ab4058400b802e006400f8b330016) (ReplayFast.packedGroup 6 0x1c0288049144e021c0c2403f817605b44b884bf01a61e5c16b8754807b01a4012806b00b60c9c00d8039003a00ec000816f06d2082c03a93a7006e0064019807f017605b425f87930f1e1b8c3d880708067182c3429033188a15342a987d700a201243bf8185083e4b9c3e740198076121401b4013885a004a00bc013010a48dc029400b8a9a154c0424009802e016400484c900d6010c2c7805f01ce0064028807f0066010c004854f004a163c00b8ef9009602cc0058081008100260128069002e013400b8327008601ac04d80090b1e3be40258057016600fc03380a921de3ddc368860906ae0d5401e87dd0c6601740ae93951fbe2654031807f0bf6098414c8091144e12ac08880ff222502a62c0805700d615fc4ca809b007e02a424d8067002e00f4319837f1fbe0d4c365820b02ba01043cd91b305ba45d4048822500fd0136193804c81373ae402c8016808b02740634043817200ce1938017816e035401b806b0156039c04d8ef9006605bc01d80ab00120da400d8a370e9e005c3d987d900e1005e02f80291df200cc01d84850156007c24d80450f22035c00b84bd012216ac02140d782da4312021d4030b9a49d200bc01700be007c022810d09f61e743ad80291df200ec00f849b008a00cc00c804f0d7e01fc2a79375235605ac02192b109ae16942d38289056e122a06ac0e700a2019a064c0c91d09034e02483e4816702cc09140d181424ac2059c0b30d4501ee2a99345110a0e8c068406380f64b52029c05300c60c62068c8ef00fd03367ae8f5b017a398203ac0910426005403a40c9817a3f2a063c40f01d9031620380ec8187102407640bd881603b2058c40d01d9028624480ec813b0f84076409b8a26152a009c42f0025022e0af8012810f10d400940638aea004a029c5790025014629e8012809312a400940438d1a411a012c0a10115006609e9362802b005405086a2802b00540488019004a004c033805b0246154c021804b090a25dc03f80450092107c8ba860900a21f5462240518aa63ffc3d0831f0d8501260258123090a004c02484f1007e018c8a787a70f9d0126091801325fe0132021c0250026006403380870246456c216803e804b0094062804a804b0054048801900ae10e4024804500ce01ac29e805b024601443048f091d52097c8ba84350866014c62380c3009a073c0af8043031612bc01281570082045404e803e80a710cc02d853d210e1c94181405180b6048c24284390032005404880b101da141c01f80630ffa0134028854d2506107c3e787830fbe18fa028ce570f621ebc3c784cc8093012c00a8091003201fc033805b024612144bb8daf0aae018c278804c802b01240258019008a0054050806700d60cac19286a300a201fc02d8123090a014c442854d00164a0c6df860b00b6048c29e80570ea6026c02085ab1ab210d40de811d132a003c1ac40538246236c02640518d46016c09180450b52014c01f84a309e24b0c0268e5b00a20eec1a186950081014e351804b00b6048c242805700a61dfc3c780bd017603b41d3844b097e020c08281d90f1102f68bc804c81770f0c5bc40538fae1ec4091805300e1014636d8050802b028400980190d46005405cc123016f016c0334049839601243518019024600548ce80128093463c0248325008902ce242804a802b005405b8041274e012c24280b3007e13c402687fd23e64bfa05bc689002a4e9c022804b068612146f340b3a68e03b42a980b3222a107c8d98609016e4ccc40440b780ae45b4777807f07860132059c7a30f62395a058c3a90b7618ec20286a301da120c21c8fe3079a02ae75c8066815315dc00940a180d6463c0344097890203b200ac0150656011204ac327002d00060008ce681230004400408f80024f1a045c0011b4101fe000871a80eb000449f406b800217a2034c0010e25019e000871c80c700047e040598002362a02bc001118d014e00088c0809f000464e404d80022e9a025c001171101260008b62808b00045a6404180022cd201fc001173100e60008cc8806f000463f403380023312014c00117d1007e0008c8e803b0004496401b8002249a00cc00117a5005e0008a78802b00044e4400b80022982003d17f0025000600080150032002c00b801b003a2e6c59f80330d5e1fac7ff800700b6463c5ad804516aa256c5c640078016006c00a8017003a2e6c35787f30dc6001c5ca8001274e2dec5cb860b249231142a68fdb1ca2048a00dc01b003b3ae4000401b80160004193801d0036001c35787f30dc6005c000800b274e0c9c6388c8b003e3e5c646401f8032005c8c78fda8037005c0058001002a006c1938c910a36331a00dc017001600049d38015064e05fc64084f1193e006c00ed3af0075006e35787f50f6e002c00c8001124208649fd84851cae260c01b4017801600049d3801502de00a435787f30dc6005c00e8317003e0c9c00d8c81125e012200fc01900161abc3f68001274e2484105801d062e005c3fa87b70fd63ffc3f986e30e7a1e3c3bf821927f6099c00a80070052007c01c803f11922e2c62290951cae476c304846d02020adc2a6819b2366063c11f841f00261bdc8c389a1209500fe00c800b0d5e0004490801d062e005c10c85ab27f62fec9248037820e004a00fc0410eea31145af860b16c9))) (q (q (ReplayFast.packedGroup 6 0x1cc2cf866e8053009c2cf82d90d0a00a417a87590fc6037401e849900ae034a014c60b0d721824323813c804f182c196811100ca0c9c03a400580d60012011c2790009008607f80048033054400240178282001200ac14f0009004e2a780d2801710740054011825616b409a400f81c216c429840098012394a006c63508ea03a2005c01902b9001608d8041000a017c009800b002a04fc002400b87fe100401080bf026d0016009805f001a00bc026800f000a002c518806502de099c75c80e7079a205473d8011030e1cb476340119cf605bc396815302523b1a005c04d001a003c002806500160bdc032812f0022032a005c04d001a003c002806500161402008c04107fd002e12382450182008c7388028800b3f2c00b8f7f023a3964002883f133600cc52f800b02ae03c2007c0b5005d0036031804d005e017c0208149029a00340328e6307b60f347e58ef90022003c057906d080203c4062400f80c60134017805f008205240a6800d1cc601941ed83cd00224ef40b7870500de003c01382451efe06ac6818f0f1e9a3b1c7b2819725b23a32008cfcb1df2025c01b806f00220ffc02c8030806f3f2c04b80af20da1004018400d9cc6003405682471f963dfc1ed801680673f2c05080f11f1d005e0198037002e02844178d3c806f297c6a2822d181500ce04b8089146a297a006ce6303122504037801107fe003405f8143101e022c1ed8fcb1e5e10fc018400d80de003473182a08063045c062402f80c600bc0328f71009a3f2c02f80a11e0100be026801300be01040178a71006600dc77b803100ce126408c8859156100c6091806d00623af403984bf0f1a3ffc3cc8f3f25d6155c01c80c280db2f345d48bc7045a1a3404e91e30f8a27aa019d389270a2cc40198b2e805f017c0098105020e29c47bf80d9271200bc039806d1f763d8428040d9845a506419680d8820f01341238245015a041c0078f3c818b3ea40628faa82c3047c8f0415fa6d2048a00bc0171f95036e19680da82af025c08b410b80963eb405b40d9807a042c06c411782ae045c607415d80363f8a029c0531df9011654880451515056601e807302da032201dc327010100064568000806b00ec01a4157807606020a5c03b030501f601d807c828f00ec47d414580760b02032c0650001050e0d98000827b00ec1b2413b80760d8a09cc5b3000104d646e8000826716640004131800200ec412412f86f20002095cb150001049601d8dc4824300ec4de411f8076274a08ec9930001046e8e8800081e700ec07940a78076029a078c03b01e1045e01d833c822b475c000411380764a3a088c03b22e1043e01d92b6821b00ec93441098076473a083c03b1eb100ae01d802a820744b400041019bc2000207fc03b09d103ee01d820481f300ec0f840f7807620d203bc03b00ed03be01d80f681db13d400040e9a57a0002072c03b1da1038e0be800081c31a4c00040df8d22000206ec5050001036e01d8cf081b300ec4f940d78076312206ac03b11ed034e01d91c0819300ec66d40c7807633ba061c03b16bd02f601d8b60817700ec52640b980762d7205bc03b16c902ce01d8cf4816300ec67c40ab80762c82054c03b17e5029601d8bf6813700ec53e409580762a02048c03b1569023e01d8af4810f00ec5f84085807633da040c03b17a901fe01d8b3880f700ec62940758076315a038c03b18a901ae0a18113054a210a034c03b14d5019e01d891680c71424000405d800213f401d8001009e017401e936700c62c848e085570ffa12642c986090f661e741f184d707b20bbc3e3859d0ba645245af406380024d9c027805d007a0d0459485570ffa12642c986090f621ecc3c7879d09720f8c1ec805f013a01cc59891bf165d017e287800080bb3f5c000803b0d72429c7e5405980760d7a02bc4f90001014e0a58fca809f048c026c50d0001012e01d93fd273501262a7934480874db4000404189fa000201fc03b1d4100f67ed803b854e000201cc09d07c500de9378000806701cc73e40318d0a1a1c0d4402987fa032a012c26f19c9007e050854f0d16027492c83e2803b01cc8e4401980323a2c0628e9280373fa40618e9a803302c405e8fdc802f02840448a8c802b03247e140139db20002005ce791ec609447cc40099e3e02f479040079f1a02f47c54001815601a400080150012039c2a480668003019c00080b500110006193800700020414035806900b6009401d8039003e013c04781d9134e00dc00c8e5711b61ec403f878f205a4ab41d188ef0121001e04a8001020a0094035806900b60c9c00f81d9134e00dc00c8007012201d41d68bf511d60ab40418d25050200342c64007804a0c9c034806b00b60004082801f03b2269c00c8037021a042400d8039003a00ec04a82e7000e00a434484c9004a002c05d807f0c1608b46228d210fb216942d3875b0965002e03581d902de00941b4816d00f601440c8808308961e043c187b50fbe01c2003c06b062a13ec01893de80030254012806900b60c9c000803b0072001c047804f23c639fc3c786090c161ec403f859322ea004c00c400780d2009402d8327007200ec000803d000e02441c38c41006e200c005916d00fe02942168549002d001e00e805b007600949d38037003200fc03f860b0d0a00cc819854d0aa6) (ReplayFast.packedGroup 5 0x3d4c00d859100b9006e031811102aa00f41058fd90f52149c90e80fd00a2015200cc0630436010c4778101071e017c1e7400f821e018c0079425065a002c021810d01e6016c091801180fa121402e400f821a00fc079807d00c600fc02d8069002216ec01e804300020eb4007827b0502016407182010106238400b8fd1025a443200bc10b01e2084c1f7400f82de099c021800102c2003c3b3827f139a00ac07b8f431a2e22fc0cc891110ad003e031811f0242029c0058093011a3b6c7758125001e00d414f813b0b6e009c1ea8fe6802704440a3807c80232484088400d9f9202da005c00101dd00268a193ab0175001e03180248003017c02080370002043c004832d009a0c1403180d3007a010c0038333003e023c09880b28013018c0268123014200340048a5314b6002c52a400d80c6034c01e80b90017153c03993448013013409182b500122e842a780d08013018c05080d10c8a153c3eb801d1719001e0508073065a004c9a240018002001c05a8f70800f018c0038001006e0104021800b01a600f4014854f0d1e00244b6809d027202c2005c063000e000401b8041009a0cb403c8b97174a0124004c0190082010c06f83a3001a002a003c001009a057a000c0370082010c02680390076000400381230012045408e80111fd23e345ff822d01b5004602680f502450026031804100860042003c063002a006400b8041008602840298f211d363d7407580cf00223a6c0218115023a006c00393450aa2153c0d2822b03510006031803b007200dc00a8019002e01040268043087202d40088115008a0ad402380a1019a006c0048fa7268a0004092854f1daa00b40294047809a4ad2022cf0101a6007c08c403b80c600e401b8041009a010c01d80d30136007c0088094807700ec05a8a708077018c02680370072005400c8041008601840088115019a006c86287930f1e1ddc37187b1008a04241b781028073018c01e4037807e02d403180150032010c06f8037001600fc028804702c900de020804301be003608a800d02b500ce98480aa80630cb401d4027a566010c013860b2482009c305802900c6017c013804100ca1a14069809d007a010c02680a9010e01cc335402980860292013c029004e182c05e860900ca02e417685d10d7202ec0a2803101223aa4122805900963e12018c06505da17441338211043e2d42014c0270c160c941a082ed0ba21ae4a12810d00b6048c92180e7005201441c28a4b14ea154c02c83e6805313c402d812300ca02d4073805700a2044413781f5167d009e013822d00d1009e196802705b20bb40148063007a00bc01080d2805f)) (q (ReplayFast.packedGroup 4 0x674004925c800f00045188001000629c4031800114a6017c0918ef92286019452d8073033a10b42a99345012e2942000c05f00060194021804d2566048c031800d00063be45e38b93000200845d0832f1d7a1b245618023000d00360018ef9001a010c03192b30002017c187803324d6200c402878f0f7e375c5ca807300c62e5400090c5066206744e2400b8aa64d12000c00b1df20002005c0b7000a002c061800f808604cc001400b817202ec01380430156375c3e586e7146601fa002c06500070134008800b021e003c021800100b20cb419380e500ee01a418b80810036000c2dd80190026266c07c8485045a3e32001c00b001e043c008800100860164105801b064e0cb4040806901f6000c05180f88007018c034810f0016003c008800100860164026801b01f60bdc193832d01020d2401e8333002a000c08b812702960e1c00b89891ead000e00a800f00060044193832d01aa01dc0728099034e269c110880b03f62864302811f0009006e0318327065a010c0408069007a01dc072809f0226006417b802300c601ec09380d7075a3f4200cd3a700310046027803f021a018c087800b00860004034810b003a04ec00a801b1086004200ec7db013e02aa00dc00f002a006c0a380188037018c02180010216038c02c800b001e) (q (ReplayFast.packedGroup 2 0x1c2001c00d0012001c002805f00c600f40018ef9033a021402d80b5018e03240ac8097001500360028007156100261968000800f018c01e8001000e010c018400780be0004003804100cd001e00082d9005d00060018001000e03b452a8a7100c60004529805f00ca296c039902d0f1a3ffc77c91430d0e) (ReplayFast.packedGroup 0 0x1065a003c0018001064e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31157 : (runProg 6 (evenMask 217) (s31157,get4 s31157 0) p31157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h104 h108 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5013,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z5449,Z1816,Z1816⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6362 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4258 u90 90) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5122 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2041,(R Z5541 u93 93),Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R (R Z6843 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4379 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5276,Z1375,Z1375⟩,⟨(R u108 Z2280 108),Z5654,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨Z683,Z4646,Z683,Z683⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5366 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2446,Z5827,Z2446,Z2446⟩,⟨Z3675,(R Z7596 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4058 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5044,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,Z5474,Z1893,Z1893⟩,⟨(R u117 Z2855 117),(R Z6534 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4279 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5165 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5559 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R (R Z6883 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z509,(R Z4403 u93 93),Z509,Z509⟩,⟨Z1461,(R Z5314 u90 90),Z1461,Z1461⟩,⟨Z2326,Z5687,Z2326,Z2326⟩,⟨Z3445,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z4915 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5384 u90 90),Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z5954,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3733,(R Z7713 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z5068 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6710 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4305 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R Z5201 u90 90),Z1212,Z1212⟩,⟨(R u108 Z2164 108),(R Z5579 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6969 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4470,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1560,(R (R Z5331 u90 90) u93 93),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z5738,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R (R (R Z7390 u52 52) u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z773,(R Z4945 u90 90),Z773,Z773⟩,⟨Z1752,(R Z5403 u90 90),Z1752,Z1752⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6030,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7751 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5086 u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R Z5523 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4338,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5225 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2221 108),Z5612,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3328,Z7070,Z3328,Z3328⟩⟩,⟨⟨Z632,Z4562,Z632,Z632⟩,⟨(R Z1602 u93 93),(R Z5349 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2415,Z5790,Z2415,Z2415⟩,⟨Z3610,(R (R Z7520 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z800,(R Z4971 u93 93),Z800,Z800⟩,⟨Z1773,(R Z5424 u93 93),Z1773,Z1773⟩,⟨Z2651,(R Z6150 u104 104),Z2651,Z2651⟩,⟨Z3833,(R Z7809 u104 104),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z5020,Z859,Z859⟩,⟨Z1822,Z5458,Z1822,Z1822⟩,⟨Z2825,Z6378,Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4262 u90 90),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z5138 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,(R Z5545 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3031 57),(R (R Z6854 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z450,(R Z4385 u93 93),Z450,Z450⟩,⟨Z1388,Z5287,Z1388,Z1388⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5662,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩⟩,⟨⟨(R Z699 u94 94),Z4666,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z5838,Z2451,Z2451⟩,⟨Z3691,Z7615,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4066 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z5054,Z922,Z922⟩,⟨(R u117 Z1900 117),Z5480,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2860,(R Z6558 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z319 71),(R Z4284 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5564 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6899 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4414 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5318 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,⟨Z3471,Z7298,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),Z4924,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5389 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z5970,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,(R Z7733 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4134 u84 84) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5073 u84 84) u90 90),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5510 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z6729 u52 52) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4309 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,(R Z5206 u90 90),Z1224,Z1224⟩,⟨Z2189,(R Z5586 u93 93),Z2189,Z2189⟩,⟨Z3256,(R Z6995 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4486,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1572,(R (R Z5335 u90 90) u93 93),Z1572,Z1572⟩,⟨(R u126 Z2394 126),Z5750,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,(R (R Z7421 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z780 u12 12),(R Z4950 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,(R Z5409 u90 90),Z1757,Z1757⟩,⟨(R (R Z2607 u116 116) u118 118),Z6050,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3789,(R (R Z7760 u28 28) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z164,(R Z4191 u90 90),Z164,Z164⟩,⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5527 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4352,Z387,Z387⟩,⟨(R u30 Z1305 30),(R Z5229 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2233,Z5618,Z2233,Z2233⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩,⟨⟨(R Z649 u93 93),Z4582,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,(R Z5353 u90 90),Z1606,Z1606⟩,⟨Z2429,Z5800,Z2429,Z2429⟩,⟨Z3635,Z7532,Z3635,Z3635⟩⟩,⟨⟨Z804,(R Z4976 u93 93),Z804,Z804⟩,⟨Z1788,(R Z5429 u93 93),Z1788,Z1788⟩,⟨Z2657,(R Z6214 u104 104),Z2657,Z2657⟩,⟨Z3854,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,Z5024,Z877,Z877⟩,⟨(R (R Z1842 u44 44) u52 52),Z5464,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2834,(R Z6410 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z289,(R Z4268 u90 90),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5143 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,(R Z5550 u93 93),Z2053,Z2053⟩,⟨(R u121 Z3045 121),Z6866,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4390 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,Z5295,Z1392,Z1392⟩,⟨(R u108 Z2289 108),Z5672,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3417,(R Z7250 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z704 u94 94),Z4702,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z5844,Z2463,Z2463⟩,⟨Z3710,Z7631,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R Z5059 u84 84) u93 93),Z938,Z938⟩,⟨(R u117 Z1909 117),Z5488,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2865 117),(R Z6610 u104 104),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4290 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,(R Z5193 u90 90),Z1195,Z1195⟩,⟨(R u121 Z2128 121),(R Z5569 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3107 108),(R Z6922 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4418 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5322 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2345 u125 125),Z5705,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3498,(R Z7355 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R Z4937 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R Z5394 u90 90),Z1732,Z1732⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5986,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3759,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R Z4150 u84 84),Z88,Z88⟩,⟨Z982,(R (R Z5077 u84 84) u90 90),Z982,Z982⟩,⟨Z1968,(R Z5514 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2939 57),Z6757,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),Z5213,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2208,Z5592,Z2208,Z2208⟩,⟨(R (R Z3260 u125 125) u128 128),Z7019,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4510,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1585,(R Z5340 u90 90),Z1585,Z1585⟩,⟨Z2403,Z5763,Z2403,Z2403⟩,⟨Z3568,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z788,Z4960,Z788,Z788⟩,⟨Z1761,(R Z5416 u90 90),Z1761,Z1761⟩,⟨Z2613,Z6070,Z2613,Z2613⟩,⟨Z3824,(R (R Z7774 u52 52) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R Z4200 u93 93),Z194,Z194⟩,⟨Z1103,(R (R Z5105 u84 84) u93 93),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5532 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),Z6817,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4366,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5234 u93 93),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5633,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3355,(R Z7130 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z653,Z4594,Z653,Z653⟩,⟨Z1637,(R Z5357 u90 90),Z1637,Z1637⟩,⟨Z2435,Z5809,Z2435,Z2435⟩,⟨Z3647,(R (R Z7550 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5436,Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z6266,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,Z5035,Z897,Z897⟩,⟨(R u108 Z1853 108),Z5470,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2851 u53 53),(R (R Z6486 u52 52) u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z293,(R Z4274 u90 90),Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5148 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5554 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3055 121),(R (R Z6872 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4396 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),Z5304,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5680,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7262,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),Z4730,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2481 108),Z5854,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3716,(R Z7688 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5064 u84 84),Z943,Z943⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨Z2876,(R (R Z6666 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z328 71),(R Z4295 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5197 u90 90),Z1203,Z1203⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5574 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3211,(R Z6936 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4442,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1553,(R (R Z5327 u90 90) u93 93),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z5731,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3508,(R Z7372 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z749 71),(R Z4941 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5398 u90 90),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6010 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3763,(R (R Z7743 u28 28) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5081 u84 84) u90 90),Z1044,Z1044⟩,⟨(R Z1975 u118 118),(R Z5519 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2946 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4326,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5220,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2213 u44 44),Z5601,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩,⟨⟨Z620,Z4534,Z620,Z620⟩,⟨Z1597,(R Z5344 u90 90),Z1597,Z1597⟩,⟨Z2408,Z5776,Z2408,Z2408⟩,⟨Z3574,Z7471,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z796 76),(R Z4967 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,(R Z5420 u93 93),Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R (R Z6094 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3828,(R (R Z7794 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5113 u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5536 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4373 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5263,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2276 108),Z5644,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3373,Z7155,Z3373,Z3373⟩⟩,⟨⟨Z663,Z4618,Z663,Z663⟩,⟨(R Z1653 u94 94),(R Z5362 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2440,Z5818,Z2440,Z2440⟩,⟨Z3658,(R (R Z7586 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z840 65),Z4993,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5441,Z1808,Z1808⟩,⟨(R u117 Z2757 117),Z6318,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5454,Z1817,Z1817⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6366,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z247,(R (R Z4259 u90 90) u93 93),Z247,Z247⟩,⟨Z1129,(R Z5127 u84 84),Z1129,Z1129⟩,⟨Z2042,(R Z5542 u93 93),Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z4380 u93 93),Z436,Z436⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5656,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩,⟨⟨Z687,Z4650,Z687,Z687⟩,⟨Z1659,(R Z5367 u90 90),Z1659,Z1659⟩,⟨Z2448,Z5829,Z2448,Z2448⟩,⟨Z3677,Z7602,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z5046,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1894 u53 53),Z5475,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2856,(R Z6538 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z316 7),(R Z4281 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5166 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5560 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z6889,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z512,(R Z4409 u93 93),Z512,Z512⟩,⟨(R Z1473 u61 61),(R Z5315 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2330,Z5688,Z2330,Z2330⟩,⟨Z3446,Z7294,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5385 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z5958,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3735,Z7715,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4126 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5070 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5506,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6716,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4306 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,(R Z5202 u90 90),Z1217,Z1217⟩,⟨(R u108 Z2173 108),(R Z5580 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6987 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4474,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1566,(R (R Z5332 u90 90) u93 93),Z1566,Z1566⟩,⟨(R u126 Z2390 126),Z5742,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R (R Z7409 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z774,(R Z4946 u90 90),Z774,Z774⟩,⟨Z1754,(R Z5405 u90 90),Z1754,Z1754⟩,⟨(R (R Z2585 u54 54) u58 58),Z6038,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3782,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R Z4184 u84 84),Z141,Z141⟩,⟨(R u117 Z1062 117),(R (R Z5087 u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),(R Z5524 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4342,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5226 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2222 108),Z5614,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3335,(R Z7072 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z638,Z4566,Z638,Z638⟩,⟨(R Z1603 u93 93),(R Z5350 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2417,Z5793,Z2417,Z2417⟩,⟨Z3611,(R Z7522 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z801 76),(R Z4972 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1779,(R Z5425 u93 93),Z1779,Z1779⟩,⟨Z2652,(R (R Z6162 u52 52) u116 116),Z2652,Z2652⟩,⟨Z3835,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3899,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5021,Z864,Z864⟩,⟨Z1825,Z5461,Z1825,Z1825⟩,⟨Z2830,(R Z6382 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z271,(R Z4263 u90 90),Z271,Z271⟩,⟨(R u7 Z1139 7),(R Z5139 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R Z5546 u93 93),Z2048,Z2048⟩,⟨(R u57 Z3032 57),(R (R Z6861 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,(R Z4386 u93 93),Z459,Z459⟩,⟨Z1389,Z5289,Z1389,Z1389⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5665,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3412,Z7224,Z3412,Z3412⟩⟩,⟨⟨(R Z701 u94 94),Z4676,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5372 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2452,Z5840,Z2452,Z2452⟩,⟨Z3696,(R (R Z7616 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4067 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z5055,Z924,Z924⟩,⟨Z1902,Z5481,Z1902,Z1902⟩,⟨(R u117 Z2862 117),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4286 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5180 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5565 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6901,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4415 u93 93),Z519,Z519⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5319 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2339,Z5697,Z2339,Z2339⟩,⟨Z3472,Z7300,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5390 u90 90),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5974,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3756,(R Z7734 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4138 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R (R Z5074 u84 84) u90 90) u93 93),Z971,Z971⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5511 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6738 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4310 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,(R Z5207 u90 90),Z1228,Z1228⟩,⟨Z2200,Z5587,Z2200,Z2200⟩,⟨Z3257,(R (R Z6996 u28 28) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4490,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1577,(R (R Z5337 u90 90) u93 93),Z1577,Z1577⟩,⟨Z2396,Z5753,Z2396,Z2396⟩,⟨Z3547,(R (R Z7442 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z783 u12 12),(R Z4951 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,(R Z5410 u90 90),Z1758,Z1758⟩,⟨(R (R Z2608 u116 116) u118 118),Z6054,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3792,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4192 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u30 Z1081 30),(R (R Z5102 u84 84) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1996 7),(R Z5529 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6813 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4360,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5230 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z5619,Z2241,Z2241⟩,⟨Z3351,(R (R Z7105 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),Z4585,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 Z1609 30),(R Z5354 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2430,Z5802,Z2430,Z2430⟩,⟨Z3642,(R (R Z7537 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z808,(R Z4977 u93 93),Z808,Z808⟩,⟨Z1790,(R Z5430 u93 93),Z1790,Z1790⟩,⟨Z2658,(R (R Z6226 u52 52) u116 116),Z2658,Z2658⟩,⟨Z3858,(R (R Z7830 u52 52) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,Z5028,Z879,Z879⟩,⟨(R (R Z1844 u44 44) u52 52),Z5466,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2842,Z6418,Z2842,Z2842⟩⟩,⟨⟨Z290,(R Z4271 u90 90),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5145 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z5551 u93 93),Z2054,Z2054⟩,⟨(R u121 Z3046 121),(R (R Z6867 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4391 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨Z2295,Z5673,Z2295,Z2295⟩,⟨Z3422,(R (R Z7252 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5376 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5845,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3712,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨(R u117 Z1911 117),Z5489,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2866 117),(R (R Z6622 u52 52) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4291 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R (R Z5194 u90 90) u93 93),Z1197,Z1197⟩,⟨Z2131,(R Z5570 u93 93),Z2131,Z2131⟩,⟨(R (R Z3119 u116 116) u128 128),Z6923,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4419 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5324 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2346 u125 125),Z5712,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3500,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4938 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z5395 u90 90),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z5990 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,(R Z7740 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5078 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5515 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1233 u84 84),Z5215,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2209,Z5593,Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7020 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4518,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1586,(R Z5341 u90 90),Z1586,Z1586⟩,⟨Z2404,Z5765,Z2404,Z2404⟩,⟨Z3569,(R (R Z7459 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z790 76),Z4961,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1762,(R Z5417 u90 90),Z1762,Z1762⟩,⟨Z2625,Z6078,Z2625,Z2625⟩,⟨Z3825,(R Z7777 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4230,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5108 u84 84) u93 93),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5533 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6822,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4370 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z5237,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2273 108),Z5637,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,(R (R Z7132 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z654,Z4602,Z654,Z654⟩,⟨Z1638,(R Z5358 u90 90),Z1638,Z1638⟩,⟨Z2437,Z5810,Z2437,Z2437⟩,⟨Z3651,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5437,Z1797,Z1797⟩,⟨(R Z2663 u116 116),(R (R Z6286 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨(R u108 Z1859 108),Z5471,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u117 Z2852 117),Z6502,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z294,(R Z4275 u90 90),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5149 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5556 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3056 121),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z484,(R Z4397 u93 93),Z484,Z484⟩,⟨(R u76 Z1439 76),Z5311,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5682,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,(R Z7273 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4904 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5381 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5856,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3718,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z5065 u84 84),Z954,Z954⟩,⟨Z1925,Z5496,Z1925,Z1925⟩,⟨Z2878,(R Z6678 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),(R Z4296 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,(R Z5198 u90 90),Z1205,Z1205⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5575 u93 93),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6937,Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4450,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1554,(R (R Z5328 u90 90) u93 93),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z5732,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,(R Z7378 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z751 71),(R Z4942 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5400 u90 90),Z1746,Z1746⟩,⟨Z2560,Z6018,Z2560,Z2560⟩,⟨Z3775,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5082 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5520 u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R Z6783 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4329,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5222 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2216 108),Z5602,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3323,Z7056,Z3323,Z3323⟩⟩,⟨⟨Z621,Z4542,Z621,Z621⟩,⟨Z1598,(R Z5345 u90 90),Z1598,Z1598⟩,⟨Z2409,Z5778,Z2409,Z2409⟩,⟨Z3575,(R (R Z7472 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z797 76),(R Z4968 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1767,(R Z5421 u93 93),Z1767,Z1767⟩,⟨(R Z2635 u52 52),Z6114,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3829,Z7800,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5114 u84 84) u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2035,(R Z5537 u93 93),Z2035,Z2035⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4374 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5265,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5646,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3375,(R (R Z7156 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u30 Z664 30),Z4622,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5363 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2441,Z5820,Z2441,Z2441⟩,⟨Z3661,(R Z7590 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),Z4996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z5443,Z1813,Z1813⟩,⟨(R u117 Z2758 117),(R Z6330 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5455,Z1818,Z1818⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6370,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4260 u90 90) u93 93),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5128 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,(R Z5543 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3029 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4382 u93 93),Z440,Z440⟩,⟨Z1381,Z5280,Z1381,Z1381⟩,⟨(R u108 Z2282 108),Z5658,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3386,(R (R Z7200 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z693,Z4654,Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z5368 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z5835,Z2449,Z2449⟩,⟨Z3689,(R (R Z7603 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4060 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5048,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),Z5476,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2857,(R Z6542 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z317 7),(R Z4282 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5172 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5561 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3069,(R Z6891 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R Z514 u12 12),(R Z4411 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5316 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2332,Z5691,Z2332,Z2332⟩,⟨Z3469,Z7295,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R Z4921 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R Z5387 u90 90),Z1720,Z1720⟩,⟨(R u57 Z2521 57),Z5962,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3737,(R (R Z7716 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4128 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z5071 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1947 u54 54),Z5508,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6724,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4307 u90 90),Z334,Z334⟩,⟨Z1222,(R Z5203 u90 90),Z1222,Z1222⟩,⟨(R u108 Z2177 108),(R Z5584 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3254,(R (R Z6990 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4478,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1569,(R (R Z5333 u90 90) u93 93),Z1569,Z1569⟩,⟨(R u126 Z2391 126),Z5744,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7416,Z3521,Z3521⟩⟩,⟨⟨Z778,(R Z4947 u90 90),Z778,Z778⟩,⟨Z1755,(R Z5406 u90 90),Z1755,Z1755⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6042,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R (R Z7754 u28 28) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4186 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1070 u93 93),(R (R Z5088 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),(R Z5525 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4348,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5227 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2223 108),Z5616,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3337,Z7073,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u93 93),Z4570,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1604,(R Z5351 u90 90),Z1604,Z1604⟩,⟨Z2427,Z5794,Z2427,Z2427⟩,⟨Z3613,(R Z7523 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z802 76),(R Z4973 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1782,(R Z5426 u93 93),Z1782,Z1782⟩,⟨Z2655,Z6178,Z2655,Z2655⟩,⟨Z3837,(R (R Z7815 u52 52) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z5022,Z868,Z868⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨Z2831,Z6390,Z2831,Z2831⟩⟩,⟨⟨Z287,(R Z4266 u90 90),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5141 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R Z5548 u93 93),Z2050,Z2050⟩,⟨(R u57 Z3033 57),Z6863,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,(R Z4387 u93 93),Z460,Z460⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5667,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3413,(R (R Z7225 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z702 u94 94),Z4698,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5373 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2453,Z5841,Z2453,Z2453⟩,⟨Z3707,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5057 u84 84) u90 90),Z926,Z926⟩,⟨(R u117 Z1903 117),Z5482,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),(R (R Z6594 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4288 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5566 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6919,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4416 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5320 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2342 u125 125),Z5700,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3475,Z7329,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z739 71),Z4935,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R Z5391 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,(R (R Z7736 u28 28) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R (R Z5075 u84 84) u90 90),Z973,Z973⟩,⟨Z1955,(R Z5512 u93 93),Z1955,Z1955⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6741,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4311 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z5208 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,Z5588,Z2204,Z2204⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4494,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1578,(R (R Z5338 u90 90) u93 93),Z1578,Z1578⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨Z3550,(R Z7445 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z785 76),(R Z4952 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1759,(R Z5411 u90 90),Z1759,Z1759⟩,⟨(R Z2611 u118 118),Z6058,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3820,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4197 u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u30 Z1087 30),(R (R Z5103 u84 84) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),(R Z5530 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5232 u93 93),Z1341,Z1341⟩,⟨(R u108 Z2270 108),Z5626,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3352,Z7106,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),Z4586,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1614,(R Z5355 u90 90),Z1614,Z1614⟩,⟨Z2431,Z5804,Z2431,Z2431⟩,⟨Z3644,(R Z7547 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z811,(R Z4978 u93 93),Z811,Z811⟩,⟨Z1791,Z5432,Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6238,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3859,(R (R (R Z7846 u52 52) u104 104) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z5029,Z882,Z882⟩,⟨(R u108 Z1846 108),Z5467,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2849 u53 53),(R Z6430 u104 104),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z291,(R Z4272 u90 90),Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5552 u93 93),Z2055,Z2055⟩,⟨(R u121 Z3047 121),Z6868,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z4392 u93 93),Z473,Z473⟩,⟨(R u76 Z1426 76),Z5301,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z5675,Z2310,Z2310⟩,⟨Z3424,(R Z7254 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4706,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5850,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3713,(R Z7668 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z5062 u84 84),Z941,Z941⟩,⟨(R u117 Z1914 117),Z5491,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2868,(R Z6634 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z326 71),(R Z4292 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,(R Z5195 u90 90),Z1200,Z1200⟩,⟨Z2136,(R Z5571 u93 93),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6925,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,Z4422,Z535,Z535⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5325 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2347 u125 125),Z5716,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z7367,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4939 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5396 u90 90),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z5994,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3761,(R Z7741 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5079 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5516 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2941 57),(R Z6769 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4318,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),Z5216,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2210 u44 44),Z5598,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z599,Z4526,Z599,Z599⟩,⟨Z1588,(R Z5342 u90 90),Z1588,Z1588⟩,⟨Z2406,Z5773,Z2406,Z2406⟩,⟨Z3570,(R Z7463 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z794,Z4964,Z794,Z794⟩,⟨Z1763,(R Z5418 u93 93),Z1763,Z1763⟩,⟨Z2629,(R Z6082 u104 104),Z2629,Z2629⟩,⟨Z3826,(R (R Z7780 u52 52) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4233,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z5109 u84 84) u93 93),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5534 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6832,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4371 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5241,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2274 108),Z5638,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u30 Z655 30),Z4610,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1640,(R Z5360 u90 90),Z1640,Z1640⟩,⟨Z2438,Z5816,Z2438,Z2438⟩,⟨Z3653,(R (R Z7564 u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z825 1),Z4988,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨(R Z2664 u116 116),Z6294,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4050 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5472,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u117 Z2853 117),(R Z6514 u104 104),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z295,(R Z4276 u90 90),Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5557 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R (R Z6881 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4399 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5312,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5685,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4905 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5382 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z5861,Z2507,Z2507⟩,⟨Z3719,(R (R Z7703 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4117,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z5066 u84 84),Z958,Z958⟩,⟨Z1928,Z5498,Z1928,Z1928⟩,⟨Z2888,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z330 71),(R Z4303 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1206,(R Z5199 u90 90),Z1206,Z1206⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5576 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6939,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4458,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1557,(R (R Z5329 u90 90) u93 93),Z1557,Z1557⟩,⟨(R u126 Z2384 126),Z5733,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7380,Z3512,Z3512⟩⟩,⟨⟨Z758,(R Z4943 u90 90),Z758,Z758⟩,⟨Z1750,(R Z5401 u90 90),Z1750,Z1750⟩,⟨Z2570,(R (R Z6022 u52 52) u116 116),Z2570,Z2570⟩,⟨Z3776,(R Z7748 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5083 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,(R Z5521 u93 93),Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6786,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4330,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5223 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2217 108),Z5607,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3324,(R Z7058 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z626,Z4554,Z626,Z626⟩,⟨(R Z1600 u93 93),(R Z5346 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2411,Z5782,Z2411,Z2411⟩,⟨Z3579,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z798,(R Z4969 u93 93),Z798,Z798⟩,⟨Z1770,(R Z5422 u93 93),Z1770,Z1770⟩,⟨(R Z2637 u52 52),(R Z6130 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3830,(R (R Z7801 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5120 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2036,(R Z5539 u93 93),Z2036,Z2036⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4375 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5267,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5651,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3376,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z679,Z4630,Z679,Z679⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5364 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2443,Z5821,Z2443,Z2443⟩,⟨Z3663,(R Z7594 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),Z4997,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5445,Z1814,Z1814⟩,⟨(R u117 Z2761 117),(R (R Z6342 u52 52) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5018,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5457,Z1819,Z1819⟩,⟨(R (R u117 Z2771 117) u125 125),Z6374,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4261 u90 90),Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5132 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,(R Z5544 u93 93),Z2045,Z2045⟩,⟨(R u57 Z3030 57),Z6849,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z447,(R Z4383 u93 93),Z447,Z447⟩,⟨Z1384,Z5282,Z1384,Z1384⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5661,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z696,Z4662,Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5370 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2450,Z5837,Z2450,Z2450⟩,⟨Z3690,(R Z7613 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4065 u93 93),Z35,Z35⟩,⟨Z917,Z5050,Z917,Z917⟩,⟨Z1899,Z5479,Z1899,Z1899⟩,⟨Z2859,(R (R Z6550 u28 28) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5175 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5563 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),(R Z4413 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5317 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2334,Z5692,Z2334,Z2334⟩,⟨Z3470,(R Z7297 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R Z4923 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5388 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z5966,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3738,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4133 u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R Z5072 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5509 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6726 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4308 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,(R Z5205 u90 90),Z1223,Z1223⟩,⟨Z2187,(R Z5585 u93 93),Z2187,Z2187⟩,⟨Z3255,(R Z6993 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z586 76),Z4482,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1571,(R (R Z5334 u90 90) u93 93),Z1571,Z1571⟩,⟨(R u126 Z2393 126),Z5746,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z7420,Z3545,Z3545⟩⟩,⟨⟨(R Z779 u12 12),(R Z4949 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1756,(R Z5407 u90 90),Z1756,Z1756⟩,⟨Z2596,Z6046,Z2596,Z2596⟩,⟨Z3787,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4190 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,(R Z5093 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5526 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4350,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u30 Z1294 30),(R Z5228 u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 Z2224 108),Z5617,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3339,Z7100,Z3339,Z3339⟩⟩,⟨⟨Z647,Z4578,Z647,Z647⟩,⟨(R Z1605 u93 93),(R Z5352 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2428,Z5796,Z2428,Z2428⟩,⟨Z3620,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z803 76),(R Z4974 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1787,(R Z5428 u93 93),Z1787,Z1787⟩,⟨Z2656,(R Z6194 u28 28),Z2656,Z2656⟩,⟨Z3840,(R (R Z7817 u52 52) u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3911 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z5023,Z875,Z875⟩,⟨(R (R Z1839 u44 44) u52 52),Z5463,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2833,(R (R Z6394 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z288,(R Z4267 u90 90),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5142 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z5549 u93 93),Z2052,Z2052⟩,⟨(R u57 Z3034 57),(R Z6864 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4389 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,Z5293,Z1391,Z1391⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5671,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3415,(R Z7249 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z703 u94 94),Z4700,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z5842,Z2454,Z2454⟩,⟨Z3708,(R (R Z7630 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,(R Z5058 u84 84),Z928,Z928⟩,⟨(R u117 Z1905 117),Z5485,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),Z6602,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4289 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R Z5182 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2126 121),(R Z5567 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6920,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4417 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5321 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2344 u125 125),Z5701,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3495,(R (R Z7330 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z740 71),Z4936,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1731,(R Z5392 u90 90),Z1731,Z1731⟩,⟨(R u121 Z2542 121),Z5982,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3758,(R Z7738 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z87,(R Z4146 u84 84),Z87,Z87⟩,⟨Z976,(R (R Z5076 u84 84) u90 90),Z976,Z976⟩,⟨Z1957,(R Z5513 u93 93),Z1957,Z1957⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z6746 u52 52) u116 116),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4314 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1230 u84 84),Z5211,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2207,Z5589,Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7017 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4506,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1584,(R (R Z5339 u90 90) u93 93),Z1584,Z1584⟩,⟨Z2402,Z5762,Z2402,Z2402⟩,⟨Z3564,(R Z7446 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z787,Z4956,Z787,Z787⟩,⟨Z1760,(R Z5415 u90 90),Z1760,Z1760⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6062 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3823,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4199 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,(R (R Z5104 u84 84) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5531 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R (R Z6816 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4364,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R Z5233 u93 93),Z1353,Z1353⟩,⟨(R u108 Z2271 108),Z5632,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3353,(R (R Z7126 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z652,Z4590,Z652,Z652⟩,⟨(R u30 Z1620 30),(R Z5356 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2433,Z5806,Z2433,Z2433⟩,⟨Z3645,Z7549,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4979,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,Z5433,Z1792,Z1792⟩,⟨(R Z2661 u116 116),(R Z6254 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3860,(R (R (R Z7848 u52 52) u104 104) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,Z5031,Z887,Z887⟩,⟨Z1848,Z5468,Z1848,Z1848⟩,⟨Z2850,(R (R Z6442 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z292,(R Z4273 u90 90),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5147 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5553 u93 93),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z6869 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4394 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1427,Z5302,Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z5679,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5379 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5852,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3715,(R (R Z7671 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R Z5063 u84 84),Z942,Z942⟩,⟨Z1919,Z5492,Z1919,Z1919⟩,⟨Z2869,(R (R Z6646 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z327 71),(R Z4294 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1201,(R Z5196 u90 90),Z1201,Z1201⟩,⟨Z2145,(R Z5572 u93 93),Z2145,Z2145⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6934,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z545,Z4434,Z545,Z545⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2377 126),Z5730,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z7370,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R Z4940 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5397 u90 90),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6002,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3762,(R Z7742 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5080 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5518 u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),Z6772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4322,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z5599,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z7037,Z3319,Z3319⟩⟩,⟨⟨Z609,Z4530,Z609,Z609⟩,⟨Z1589,(R Z5343 u90 90),Z1589,Z1589⟩,⟨Z2407,Z5774,Z2407,Z2407⟩,⟨Z3572,(R (R Z7466 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z795 76),(R Z4966 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1764,(R Z5419 u93 93),Z1764,Z1764⟩,⟨Z2632,Z6090,Z2632,Z2632⟩,⟨Z3827,(R (R (R Z7789 u52 52) u104 104) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4249,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5112 u84 84) u93 93),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5535 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6837 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4372 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5246,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5642,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3372,(R (R Z7150 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z657,Z4614,Z657,Z657⟩,⟨Z1649,(R Z5361 u90 90),Z1649,Z1649⟩,⟨Z2439,Z5817,Z2439,Z2439⟩,⟨Z3656,(R (R Z7576 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z827 1),Z4992,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1805,Z5440,Z1805,Z1805⟩,⟨Z2665,(R Z6310 u28 28),Z2665,Z2665⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4057 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5041,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨(R u117 Z2854 117),(R (R Z6526 u52 52) u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z296,(R Z4278 u90 90),Z296,Z296⟩,⟨(R u71 Z1165 71),(R Z5157 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R Z5558 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),Z6882,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4402 u93 93),Z493,Z493⟩,⟨(R u30 Z1450 30),(R (R Z5313 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2323,Z5686,Z2323,Z2323⟩,⟨Z3443,(R (R Z7276 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4907 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5383 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z5872,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,(R (R Z7710 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,(R Z5067 u84 84),Z961,Z961⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6702 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4304 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5200 u90 90),Z1210,Z1210⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5578 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6957 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4466,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1558,(R (R Z5330 u90 90) u93 93),Z1558,Z1558⟩,⟨(R u126 Z2386 126),Z5736,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,(R (R Z7381 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨Z768,(R Z4944 u90 90),Z768,Z768⟩,⟨Z1751,(R Z5402 u90 90),Z1751,Z1751⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6026,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R (R Z7749 u28 28) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5085 u84 84) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),(R Z5522 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6788 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5224 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2220 108),Z5610,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩,⟨⟨Z629,Z4555,Z629,Z629⟩,⟨(R Z1601 u93 93),(R Z5347 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2413,Z5789,Z2413,Z2413⟩,⟨Z3591,(R (R Z7499 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z799,(R Z4970 u93 93),Z799,Z799⟩,⟨Z1771,(R Z5423 u93 93),Z1771,Z1771⟩,⟨(R Z2638 u52 52),Z6138,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3831,(R Z7803 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4257 u90 90) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5121 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2038,(R Z5540 u93 93),Z2038,Z2038⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4377 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z5274,Z1372,Z1372⟩,⟨(R u108 Z2279 108),Z5652,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨Z680,Z4638,Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5365 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2444,Z5823,Z2444,Z2444⟩,⟨Z3672,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),Z5006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6350,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31157 ok31157)
